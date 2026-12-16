/-
Word arithmetic for shifts across adjacent limbs.
-/
module

public import Perennial.Proof.math.big.Vector
public import Perennial.Proof.math.bits.Shift

@[expose] public section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem shift_mask (u : w64) (hu : u.toNat < 64) : u &&& W64 63 = u := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 6) hu

export Perennial.math.bits (shift_join shift_split shift_left_step shift_right_step)

/-- An input word is either in a separate slice or in a region of the
output that the loop has not overwritten when it reads this index. -/
def shiftSource [GooseExts] [GoSemanticsFunctions] (safe : Nat → Nat → Prop)
    (z x a : GoSlice) (zs xs extra : List w64) : Prop :=
  ∀ i w, xs[i]? = some w →
    (∃ j, safe i j ∧ zs[j]? = some w ∧ sliceIndexRef w64 i x = sliceIndexRef w64 j z) ∨
    (∃ j : Nat, extra[j]? = some w ∧ sliceIndexRef w64 i x = sliceIndexRef w64 j a)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_read_shift [package_sem : math.big.Assumptions]
    (safe : Nat → Nat → Prop) (z x a : GoSlice) (zs xs extra rs : List w64)
    (dq : DFrac) (i : Int) (w : w64) (hi : 0 ≤ i) (hw : xs[i.toNat]? = some w)
    (ha : shiftSource safe z x a zs xs extra)
    (hr : ∀ j, safe i.toNat j → rs[j]? = zs[j]?) :
    {{ (z ↦* rs ∗ a ↦*{dq} extra : IProp GF) }}
      (App (Val (GoInstruction (GoLoad Word.ty))) (Val #(sliceIndexRef w64 i x)))
    {{ RET #w; z ↦* rs ∗ a ↦*{dq} extra }} := by
  wp_start as ⟨Hz, Ha⟩
  rcases ha _ _ hw with ⟨j, hj, hv, he⟩ | ⟨j, hv, he⟩
  · rw [Int.toNat_of_nonneg hi] at he
    rw [he]
    wp_apply wp_load_slice_index z j rs _ w (by omega) $$ [Hz] as Hz
    · iframe; ipureintro; simpa using (hr j hj).trans hv
    iapply HΦ
    iframe
  rw [Int.toNat_of_nonneg hi] at he
  rw [he]
  wp_apply wp_load_slice_index a j extra dq w (by omega) $$ [Ha] as Ha
  · iframe; ipureintro; simpa using hv
  iapply HΦ
  iframe

end Perennial.math.big
