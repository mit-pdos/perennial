/-
Subtracting a trial product and correcting a possible borrow in divBasic.
-/
module

public import Perennial.Proof.math.big.LongDivision
public import Perennial.Proof.math.big.Operand
public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.addVV

@[expose] public section

namespace Perennial.math.big

/-- The subtraction may use n words in the first iteration, or n+1 words
with an explicit high word. -/
structure TrialDifference (u : Int) (vs rs : List w64) (q c : w64) : Prop where
  nonneg : 0 ≤ u
  lower : (uint.Z q - 1) * natValue vs ≤ u
  upper : u < (uint.Z q + 1) * natValue vs
  borrow : uint.Z c ≤ 1
  sub : natValue rs - radix rs.length * uint.Z c = u - uint.Z q * natValue vs

namespace TrialDifference

variable {u : Int} {vs rs : List w64} {q c : w64} (st : TrialDifference u vs rs q c)
include st

theorem exact_digit (hz : c = W64 0) :
    u = uint.Z q * natValue vs + natValue rs ∧ natValue rs < natValue vs := by
  have he := st.sub
  have hu := st.upper
  rw [hz, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero] at he
  rw [Int.add_mul, Int.one_mul] at hu
  omega

theorem borrow_digit (hc : c ≠ W64 0) :
    0 < uint.Z q ∧ radix rs.length ≤ natValue rs + natValue vs ∧
      natValue rs + natValue vs < radix rs.length + natValue vs := by
  have he := st.sub
  have hb := st.borrow
  have hl := st.lower
  have := st.nonneg
  have hr := natValue_lt_radix rs
  rw [show uint.Z c = 1 by word, Int.mul_one] at he
  rw [Int.sub_mul, Int.one_mul] at hl
  refine ⟨?_, by omega, by omega⟩
  by_cases h : uint.Z q = 0
  · rw [h, Int.zero_mul] at he; omega
  word

theorem corrected (hc : c ≠ W64 0) (out : List w64)
    (ha : natValue out + radix rs.length = natValue rs + natValue vs) :
    u = uint.Z (q - W64 1) * natValue vs + natValue out ∧ natValue out < natValue vs := by
  have he := st.sub
  have hb := st.borrow
  have hp := st.borrow_digit hc
  rw [show uint.Z c = 1 by word, Int.mul_one] at he
  rw [show uint.Z (q - W64 1) = uint.Z q - 1 by have := hp.1; word, Int.sub_mul, Int.one_mul]
  omega

theorem short (hc : c ≠ W64 0) (out : List w64) (f : w64)
    (hl : out.length = rs.length) (hf₁ : uint.Z f ≤ 1)
    (ha : natValue out + radix rs.length * uint.Z f = natValue rs + natValue vs) :
    u = uint.Z (q - W64 1) * natValue vs + natValue out ∧ natValue out < natValue vs := by
  have hb := st.borrow_digit hc
  have ho := natValue_lt_radix out
  rw [hl] at ho
  have hf : 1 ≤ uint.Z f := by
    by_cases hz : uint.Z f = 0
    · rw [hz, Int.mul_zero] at ha; omega
    word
  apply st.corrected hc
  rw [show uint.Z f = 1 by omega, Int.mul_one] at ha
  exact ha

theorem long (hc : c ≠ W64 0) (lo out : List w64) (x f : w64)
    (hs : rs = lo ++ [x]) (hl : lo.length = vs.length) (ho : out.length = vs.length)
    (ha : natValue out + radix vs.length * uint.Z f = natValue lo + natValue vs) :
    u = uint.Z (q - W64 1) * natValue vs + natValue (out ++ [x + f]) ∧
      natValue (out ++ [x + f]) < natValue vs := by
  have hb := st.borrow_digit hc
  have h₁ := natValue_lt_radix out
  rw [ho] at h₁
  have h₂ := natValue_lt_radix vs
  have h₀ := natValue_nonneg out
  have he : natValue out + radix vs.length * (uint.Z x + uint.Z f) =
      natValue rs + natValue vs := by
    rw [hs, natValue_snoc, hl, Int.mul_add]; omega
  have hw : radix rs.length = radix vs.length * 2^64 := by
    rw [hs, List.length_append, hl, List.length_singleton, radix_succ]
  rw [hw] at hb
  have hf : uint.Z x + uint.Z f = 2^64 := by
    have hp := Int.le_of_lt (radix_pos vs.length)
    by_cases h : uint.Z x + uint.Z f < 2^64
    · have := Int.mul_le_mul_of_nonneg_left (show uint.Z x + uint.Z f ≤ 2^64 - 1 by omega) hp
      rw [Int.mul_sub, Int.mul_one] at this
      omega
    by_cases h' : 2^64 < uint.Z x + uint.Z f
    · have := Int.mul_le_mul_of_nonneg_left (show 2^64 + 1 ≤ uint.Z x + uint.Z f by omega) hp
      rw [Int.mul_add, Int.mul_one] at this
      omega
    omega
  apply st.corrected hc
  rw [natValue_snoc, show uint.Z (x + f) = 0 by word, Int.mul_zero, Int.add_zero, hw]
  rw [hf] at he
  exact he

end TrialDifference

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_inplace_subVV (wp_vec : subVV.spec (GF := GF) (hG := hG))
    (z x : GoSlice) (zs xs : List w64) (dq : DFrac)
    (he : x.len = z.len) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dq} xs }}
      (App (App (App (Val (@! subVV)) (Val #z)) (Val #z)) (Val #x))
    {{ (c : w64), RET #c; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dq} xs ∗
        ⌜uint.Z c ≤ 1 ∧ natValue rs - radix rs.length * uint.Z c =
          natValue zs - natValue xs⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hx⟩ HΦ
  ihave %hz := ownSlice_len $$ Hz
  ihave %hx := ownSlice_len $$ Hx
  -- When the product is zero its normalized slice is empty. Its pointer
  -- can then coincide with the destination even with separate ownership.
  ihave %ha : (⌜x.ptr = z.ptr → xs = zs⌝ : IProp GF) $$ [Hz Hx]
  · by_cases hp : 0 < sint.Z z.len
    · ihave %hne := words_ne z x zs xs dq (by word) (by word) $$ [$Hz $Hx]
      ipureintro; exact fun e => absurd e hne
    ipureintro
    rw [show zs = [] from List.eq_nil_of_length_eq_zero (by word),
        show xs = [] from List.eq_nil_of_length_eq_zero (by word)]
    exact fun _ => rfl
  ihave Hread : (otherWords z x xs dq ∗ (otherWords z x xs dq -∗ x ↦*{dq} xs) : IProp GF) $$ [Hx]
  · unfold otherWords
    split
    · isplitl []; · ipureintro; trivial
      iintro _; iframe
    iframe Hx
    iintro Hx; iframe
  icases Hread with ⟨Hx, Hback⟩
  have h := wp_vec z z x zs zs xs (DFrac.own 1) dq rfl he (fun _ => rfl) ha
  wp_apply h $$ [$Hz $Hx] as %c ⟨%rs, Hr, -, Hx, %hc⟩
  · unfold otherWords; simp only [↓reduceIte]; ipureintro; trivial
  ihave Hx := Hback $$ Hx
  ihave %hr := ownSlice_len $$ Hr
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  rw [hr.1, ← hz.1]
  exact hc

theorem wp_inplace_addVV (wp_vec : addVV.spec (GF := GF) (hG := hG))
    (z x : GoSlice) (zs xs : List w64) (dq : DFrac)
    (he : x.len = z.len) (hp : 0 < sint.Z z.len) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dq} xs }}
      (App (App (App (Val (@! addVV)) (Val #z)) (Val #z)) (Val #x))
    {{ (c : w64), RET #c; ∃ rs : List w64, z ↦* rs ∗ x ↦*{dq} xs ∗
        ⌜uint.Z c ≤ 1 ∧ natValue rs + radix rs.length * uint.Z c =
          natValue zs + natValue xs⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hx⟩ HΦ
  ihave %hz := ownSlice_len $$ Hz
  ihave %hx := ownSlice_len $$ Hx
  ihave %hne := words_ne z x zs xs dq (by word) (by word) $$ [$Hz $Hx]
  have h := wp_vec z z x zs zs xs (DFrac.own 1) dq rfl he (fun _ => rfl) (fun e => absurd e hne)
  simp only [otherWords, ↓reduceIte, ite_eq_right hne] at h
  wp_apply h $$ [Hz Hx] as %c ⟨%rs, Hr, -, Hx, %hc⟩
  · iframe
  ihave %hr := ownSlice_len $$ Hr
  iapply HΦ
  iexists rs
  iframe
  ipureintro
  rw [hr.1, ← hz.1]
  exact hc

end Perennial.math.big
