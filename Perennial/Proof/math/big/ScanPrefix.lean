/- Relate a scanner with one byte of lookahead to the pure integer parser. -/
module

public import Perennial.Proof.math.big.ScanGroup
public import Perennial.Proof.math.big.Scanner

@[expose] public section

noncomputable section

namespace Perennial.math.big

def prevCode (a : DigitRun) : w32 :=
  if a.initial then W32 46 else if a.separator then W32 95 else W32 48

def finishDigits (b : Nat) (legacy : Bool) (r : DigitRun) : ParsedNumber :=
  let loneZero := legacy && r.digits == 0
  { base := if loneZero then 10 else b
    used := r.used
    digits := if loneZero then 1 else r.digits
    value := r.value
    valid := (loneZero || r.digits != 0) && !r.separator && !r.invalid }

theorem readDigits_offset (b : Nat) (auto : Bool) (k : Nat) (a : DigitRun) (xs : List w8) :
    readDigits b auto { a with used := k + a.used } xs =
      { readDigits b auto a xs with used := k + (readDigits b auto a xs).used } := by
  induction xs generalizing a with
  | nil => rfl
  | cons c cs ih =>
    simp only [readDigits]
    split
    · simpa only [DigitRun.skip,Nat.add_assoc] using ih a.skip
    split
    · simpa only [DigitRun.push,Nat.add_assoc] using ih (a.push b (digitCode b c))
    rfl

theorem parseMagnitude_start (base : Nat) (xs : List w8) :
    let p := numberPrefix base xs
    parseMagnitude base xs = finishDigits p.base p.legacy
      (readDigits p.base (base == 0) {used := p.skip, initial := p.skip == 0} (xs.drop p.skip)) := by
  intro p
  have h := readDigits_offset p.base (base == 0) p.skip {initial := p.skip == 0} (xs.drop p.skip)
  simp only [Nat.add_zero] at h
  rw [h]
  rfl

structure ScanProgress (base : w64) (bs : List w8) (start : Nat) (b code : w64)
    (a : DigitRun) : Prop where
  bounds : 2 ≤ b.toNat ∧ b.toNat ≤ 62
  digits : a.digits ≤ a.used
  prev : a.initial = true → a.separator = false
  zero : a.digits = 0 → a.value = 0
  result : parseMagnitude (sint.nat base) (bs.drop start) =
    finishDigits b.toNat (code == W64 48)
      (readDigits b.toNat (base == W64 0) a (bs.drop (start+a.used)))

variable {base : w64} {bs : List w8} {start : Nat} {b code : w64} {a : DigitRun}

theorem ScanProgress.startRun (hb : validBase base) (offset : Nat)
    (hp : numberPrefix (sint.nat base) (bs.drop start) = ⟨b.toNat,offset,code == W64 48⟩)
    (bounds : 2 ≤ b.toNat ∧ b.toNat ≤ 62) :
    ScanProgress base bs start b code {used := offset, initial := offset == 0} := by
  refine ⟨bounds,Nat.zero_le _,fun _ => rfl,fun _ => rfl,?_⟩
  have same : (sint.nat base == 0) = (base == W64 0) := by
    unfold validBase at hb
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; word
  rw [parseMagnitude_start]; dsimp only
  rw [hp,same,List.drop_drop]

theorem ScanProgress.next {c : w8} (s : ScanProgress base bs start b code a)
    (get : bs[start+a.used]? = some c) :
    parseMagnitude (sint.nat base) (bs.drop start) =
      finishDigits b.toNat (code == W64 48)
        (readDigits b.toNat (base == W64 0) a (c :: bs.drop (start+a.used+1))) := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp get
  rw [s.result,List.drop_eq_getElem_cons lt,e]

theorem ScanProgress.skip {c : w8} (s : ScanProgress base bs start b code a)
    (get : bs[start+a.used]? = some c) (sep : c = W8 95 ∧ base = W64 0) :
    ScanProgress base bs start b code a.skip := by
  refine ⟨s.bounds,by have := s.digits; simp only [DigitRun.skip]; omega,by simp [DigitRun.skip],s.zero,?_⟩
  rw [s.next get,readDigits,ite_eq_left ⟨sep.1,beq_iff_eq.mpr sep.2⟩]
  simp only [DigitRun.skip,Nat.add_assoc]

theorem ScanProgress.push {c : w8} (s : ScanProgress base bs start b code a)
    (get : bs[start+a.used]? = some c) (sep : ¬(c = W8 95 ∧ base = W64 0))
    (lt : digitCode b.toNat c < b.toNat) :
    ScanProgress base bs start b code (a.push b.toNat (digitCode b.toNat c)) := by
  refine ⟨s.bounds,Nat.succ_le_succ s.digits,fun _ => rfl,by simp [DigitRun.push],?_⟩
  rw [s.next get,readDigits,ite_eq_right (fun h => sep ⟨h.1,beq_iff_eq.mp h.2⟩),ite_eq_left lt]
  simp only [DigitRun.push,Nat.add_assoc]

theorem ScanProgress.stop {c : w8} (s : ScanProgress base bs start b code a)
    (get : bs[start+a.used]? = some c) (sep : ¬(c = W8 95 ∧ base = W64 0))
    (ge : ¬ digitCode b.toNat c < b.toNat) :
    parseMagnitude (sint.nat base) (bs.drop start) = finishDigits b.toNat (code == W64 48) a := by
  rw [s.next get,readDigits,ite_eq_right (fun h => sep ⟨h.1,beq_iff_eq.mp h.2⟩),ite_eq_right ge]

theorem ScanProgress.loneZero (baseZero : base = W64 0) (lone : bs.drop start = [W8 48]) :
    ScanProgress base bs start (W64 10) (W64 0) {used := 1,digits := 1,initial := false} := by
  refine ⟨by decide,by decide,fun _ => rfl,fun _ => rfl,?_⟩
  rw [baseZero,lone,← List.drop_drop,lone]
  rfl

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts]

def ahead (S : Nat → IProp GF) (bs : List w8) (eof : GoInterfaceOk)
    (j : Nat) (c : w8) (err : GoInterface) : IProp GF :=
  iprop((⌜bs[j]? = some c ∧ err = interface.nil⌝ ∗ S (j+1)) ∨
        (⌜j = bs.length ∧ err = interface.ok eof⌝ ∗ S j))

theorem ahead_of_get {S : Nat → IProp GF} {eof : GoInterfaceOk} {j : Nat} {c : w8}
    (get : bs[j]? = some c) :
    S (j+1) ⊢ ahead S bs eof j c interface.nil := by
  iintro HS; unfold ahead; ileft; iframe; ipureintro; exact ⟨get,rfl⟩

theorem ahead_of_end {S : Nat → IProp GF} {eof : GoInterfaceOk} {j : Nat} {c : w8}
    (he : j = bs.length) :
    S j ⊢ ahead S bs eof j c (interface.ok eof) := by
  iintro HS; unfold ahead; iright; iframe; ipureintro; exact ⟨he,rfl⟩

omit [GooseExts] in
theorem drop_of_get {j : Nat} {c : w8} (get : bs[j]? = some c) :
    bs.drop j = c :: bs.drop (j+1) := by
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp get
  rw [List.drop_eq_getElem_cons lt,e]

end Perennial.math.big
