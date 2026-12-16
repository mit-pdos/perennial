/- Integer text input, including Go's base-zero prefix and separator rules. -/
module

public import Perennial.Proof.math.big.Radix

@[expose] public section

namespace Perennial.math.big

def validBase (base : w64) := sint.Z base = 0 ∨ 2 ≤ sint.Z base ∧ sint.Z base ≤ 62

def digitCode (base : Nat) (c : w8) : Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c.toNat - 48
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 122 then c.toNat - 97 + 10
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then c.toNat - 65 + (if base ≤ 36 then 10 else 36)
  else 63

structure DigitRun where
  used : Nat := 0
  digits : Nat := 0
  value : Int := 0
  initial : Bool := true
  separator : Bool := false
  invalid : Bool := false
deriving Repr, DecidableEq

def DigitRun.push (a : DigitRun) (b d : Nat) : DigitRun :=
  { used := a.used + 1, digits := a.digits + 1, value := a.value * b + d,
    initial := false, invalid := a.invalid }

def DigitRun.skip (a : DigitRun) : DigitRun :=
  { a with
    used := a.used + 1, separator := true, initial := false,
    invalid := or (or a.invalid a.initial) a.separator }

def readDigits (base : Nat) (auto : Bool) (a : DigitRun) : List w8 → DigitRun
  | [] => a
  | c :: cs =>
    if c = W8 95 ∧ auto then readDigits base auto a.skip cs
    else if digitCode base c < base then readDigits base auto (a.push base (digitCode base c)) cs
    else a

structure NumberPrefix where
  base : Nat
  skip : Nat := 0
  legacy : Bool := false
deriving Repr, DecidableEq

def numberPrefix (base : Nat) (bs : List w8) : NumberPrefix :=
  if base ≠ 0 then { base }
  else match bs with
  | z :: c :: _ =>
    if z ≠ W8 48 then { base := 10 }
    else if c = W8 98 ∨ c = W8 66 then { base := 2, skip := 2 }
    else if c = W8 111 ∨ c = W8 79 then { base := 8, skip := 2 }
    else if c = W8 120 ∨ c = W8 88 then { base := 16, skip := 2 }
    else { base := 8, skip := 1, legacy := true }
  | _ => { base := 10 }

structure ParsedNumber where
  base : Nat
  used : Nat
  digits : Nat
  value : Int
  valid : Bool
deriving Repr, DecidableEq

def parseMagnitude (base : Nat) (bs : List w8) : ParsedNumber :=
  let p := numberPrefix base bs
  let r := readDigits p.base (base == 0) {initial := p.skip == 0} (bs.drop p.skip)
  let loneZero := p.legacy && r.digits == 0
  { base := if loneZero then 10 else p.base
    used := p.skip + r.used
    digits := if loneZero then 1 else r.digits
    value := r.value
    valid := (loneZero || r.digits != 0) && !r.separator && !r.invalid }

def signLength (bs : List w8) : Nat :=
  if bs.head? = some (W8 45) ∨ bs.head? = some (W8 43) then 1 else 0

def parseNumber (base : Nat) (bs : List w8) : ParsedNumber :=
  if bs = [] then ⟨0,0,0,0,false⟩
  else
    let skip := signLength bs
    let r := parseMagnitude base (bs.drop skip)
    { r with used := skip + r.used, value := if bs.head? = some (W8 45) then -r.value else r.value }

/-- A complete input must contain a number with no unconsumed suffix. -/
def parseInt (base : Nat) (bs : List w8) : Option Int :=
  let r := parseNumber base bs
  if r.valid ∧ r.used = bs.length then some r.value else none

example : parseInt 0 go!"-0x_Ff" = some (-255) := by decide
example : parseInt 0 go!"0_7" = some 7 := by decide
example : parseInt 0 go!"08" = none := by decide
example : parseInt 16 go!"0x12" = none := by decide
example : parseInt 0 go!"1__2" = none := by decide
example : parseInt 62 go!"Zz" = some 3817 := by decide
example : parseInt 10 go!"-0" = some 0 := by decide

theorem digitCode_radixDigit {base d : Nat} (hi : base ≤ 62) (lt : d < base) :
    digitCode base (radixDigit d) = d := by
  have ascii : ∀ i : Fin 62, (radixDigit i.val).toNat =
      if i.val < 10 then i.val+48 else if i.val < 36 then i.val+87 else i.val+29 := by decide
  have h := ascii ⟨d,by omega⟩
  unfold digitCode
  simp only at h
  grind

theorem readDigits_radix (b n : Nat) (lo : 2 ≤ b) (hi : b ≤ 62) (rest : List w8) :
    readDigits b false {} (radixMagnitude b n ++ rest) =
    readDigits b false {
      used := (radixMagnitude b n).length, digits := (radixMagnitude b n).length,
      value := n, initial := false} rest := by
  rw [radixMagnitude]
  split
  · rename_i h
    rw [List.append_assoc,readDigits_radix b (n/b) lo hi, List.singleton_append,readDigits,
      ite_eq_right (by simp),digitCode_radixDigit hi (Nat.mod_lt n (by omega)),
      ite_eq_left (Nat.mod_lt n (by omega))]
    have eq : (↑(n / b) : Int) * b + ↑(n % b) = n := by
      norm_cast; rw [Nat.mul_comm,Nat.div_add_mod]
    simp only [DigitRun.push, List.length_append, List.length_singleton, eq]
  have small : n < b := by omega
  rw [List.singleton_append,readDigits,ite_eq_right (by simp),digitCode_radixDigit hi small,
    ite_eq_left small]
  simp [DigitRun.push]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem radixMagnitude_head (b n : Nat) (hi : b ≤ 62) (lo : 2 ≤ b) :
    ∃ d < b, (radixMagnitude b n).head? = some (radixDigit d) := by
  rw [radixMagnitude]
  split
  · obtain ⟨d,lt,e⟩ := radixMagnitude_head b (n/b) hi lo
    exact ⟨d,lt,by simp [List.head?_append,e]⟩
  exact ⟨n,by omega,rfl⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem parseMagnitude_radix (b n : Nat) (lo : 2 ≤ b) (hi : b ≤ 62) :
    parseMagnitude b (radixMagnitude b n) =
    ⟨b,(radixMagnitude b n).length,(radixMagnitude b n).length,n,true⟩ := by
  have len : (radixMagnitude b n).length ≠ 0 := by
    obtain ⟨d,_,h⟩ := radixMagnitude_head b n hi lo
    intro e; rw [List.eq_nil_of_length_eq_zero e] at h; contradiction
  have read := readDigits_radix b n lo hi []
  simp only [List.append_nil,readDigits] at read
  simp [parseMagnitude,numberPrefix,show b ≠ 0 by omega,show (b == 0) = false by simp [show b ≠ 0 by omega],read,len]

theorem parseInt_radixText (b : Nat) (x : Int) (lo : 2 ≤ b) (hi : b ≤ 62) :
    parseInt b (radixText b x) = some x := by
  have mag := parseMagnitude_radix b x.natAbs lo hi
  rw [parseInt,parseNumber,ite_eq_right (radixText_nonempty _ _),radixText]
  split
  · simp [signLength,mag]; omega
  obtain ⟨d,lt,hd⟩ := radixMagnitude_head b x.natAbs hi lo
  have digit := digitCode_radixDigit hi lt
  have minus : radixDigit d ≠ W8 45 := by
    intro e; rw [e] at digit
    have : digitCode b (W8 45) = 63 := rfl
    omega
  have plus : radixDigit d ≠ W8 43 := by
    intro e; rw [e] at digit
    have : digitCode b (W8 43) = 63 := rfl
    omega
  simp only [List.nil_append,signLength,hd,Option.some.injEq,minus,plus,false_or,↓reduceIte,List.drop_zero,mag]; simp; omega

end Perennial.math.big
