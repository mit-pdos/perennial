/-
The proof of `math/big.nat.divW`.
-/
module

public import Perennial.Spec.math.big.nat__divW
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.divWVW
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Normalize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.nat.divW.wp_proof
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_divWVW : math.big.divWVW.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.divW.spec (GF := GF) (hG := hG) := fun s x ws xs d y ha hn hy => by
  wp_start as ⟨Hs, Hc, Hx⟩
  ihave %hx := operand_info s x ws xs d ha $$ [$Hs $Hx]
  ihave %hs := ownSlice_wf $$ Hs
  unfold maxAddr at hx
  wp_auto
  rw [decide_eq_false (show y ≠ W64 0 by word)]
  wp_auto
  wp_if_destruct
  · wp_method_call
    wp_auto
    wp_apply wp_set s ws x xs d ha s rfl rfl $$ [$Hs $Hc $Hx] as %q ⟨Hq, Hqc, Hb, Hx⟩
    iapply HΦ
    iexists xs
    iframe
    ipureintro
    rw [of_decide_eq_true Hif.symm]
    exact ⟨hn, by change natValue xs = natValue xs * 1 + 0; omega, by decide⟩
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    wp_auto
    icases ownSlice_slice_with_cap (W64 0) (W64 0) s ws ⟨by decide, by decide, hs.1⟩
      $$ [$Hs $Hc] with ⟨-, Hq, Hqc⟩
    simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.drop_zero]
    iapply HΦ
    iexists []
    ihave Hb : (backing s (slice.slice s w64 (W64 0) (W64 0)) : IProp GF) $$ []
    · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
    iframe
    ipureintro
    have hzero := of_decide_eq_true Hif.symm
    have he : xs = [] := List.eq_nil_of_length_eq_zero (by word)
    rw [he]
    exact ⟨by unfold natNormalized; decide, by rw [show uint.Z (zero_val w64) = 0 from rfl]; simp [natValue], hy⟩
  wp_method_call
  wp_auto
  wp_apply math.big.wp_make_owned wp_make s ws x.len (by word) (.inr (by word)) s rfl rfl
    $$ [$Hs $Hc] as %z ⟨%zs, Hz, Hzc, Ho, Hoc, %hr⟩
  ihave %hz := ownSlice_len $$ Hz
  have le : xs.length = zs.length := by word
  icases split_old_words s ws x.len $$ Ho with ⟨Ho, Hother⟩
  ihave Hoc : (oldCap s x.len : IProp GF) $$ [Hoc]
  · unfold oldCap; iexact Hoc
  ihave Hother : (oldHalf s ws x.len : IProp GF) $$ [Hother]
  · unfold oldHalf; iexact Hother
  icases borrow_operand s x z ws xs zs d x.len ha (by word) hr.2 $$ [$Hx $Ho] with ⟨Hx, Hrestore, %rx⟩
  rw [le, List.take_length] at rx
  have hx0 : x.len ≠ W64 0 := fun h => Hif (decide_eq_true h).symm
  icases operand_vector z x zs xs _ (by word) le rx $$ [$Hz $Hx] with ⟨Hz, Hx, Hback, %hax⟩
  wp_apply wp_divWVW z x zs xs _ (W64 0) y hr.1.symm hax hy $$ [$Hz $Hx]
    as %r ⟨%rs, Hz, Hx, %hv⟩
  ihave Hx := Hback $$ Hx
  icases Hrestore $$ Hx with ⟨Hx, Hhalf⟩
  wp_method_call
  wp_auto
  wp_apply math.big.wp_norm_owned wp_norm z rs $$ [$Hz $Hzc] as %q ⟨%qs, Hq, Hqc, %hu⟩
  iapply HΦ
  iexists qs
  ihave Hb := backing.normalize s z q ws x.len (fun h => (hr.2 h).1) hu.1 $$ [$Hhalf $Hother $Hoc]
  iframe
  ipureintro
  rw [hu.2.2.2]
  rw [show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.add_zero] at hv
  exact ⟨hu.2.2.1, hv⟩

end proof

end Perennial
