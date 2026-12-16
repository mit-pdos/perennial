/-
The proof of `math/big.Int.Neg`.
-/
module

public import Perennial.Spec.math.big.Int__Neg
public import Perennial.Spec.math.big.Int__Set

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

theorem math.big.Int.Neg.wp_frac (dq : DFrac)
    (wp_Set : math.big.Int.Set.fracSpec (GF := GF) (hG := hG) dq) :
    math.big.Int.Neg.fracSpec (GF := GF) (hG := hG) dq := fun p q z x => by
  wp_start as H
  wp_auto
  wp_apply wp_Set p q z x $$ H as ⟨Hp, Hq⟩
  unfold ownInt
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, %hx, %hn, %hz⟩
  wp_auto
  ihave %hl := ownSlice_len $$ Hws
  have hlen : (ws.length : _root_.Int) = sint.Z a.abs'.len := by rw [hl.1]; word
  have hzero : sint.Z (W64 0) = 0 := rfl
  wp_if_destruct
  · have hne : ws ≠ [] := by intro he; simp [he] at hlen; omega
    iapply HΦ
    iframe Hq
    iexists _, ws
    iframe
    ipureintro
    refine ⟨?_, hn, fun he => absurd he hne⟩
    cases he : a.neg' <;> simp [hx, he]
  · have he : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
    iapply HΦ
    iframe Hq
    iexists _, ws
    iframe
    ipureintro
    refine ⟨?_, hn, fun _ => rfl⟩
    simp [hx, he, natValue]

theorem math.big.Int.Neg.wp_proof
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG)) :
    math.big.Int.Neg.spec (GF := GF) (hG := hG) := by
  simpa [math.big.Int.Neg.fracSpec, math.big.Int.Neg.spec] using
    (math.big.Int.Neg.wp_frac (GF := GF) (.own 1)
      (by simpa [math.big.Int.Set.fracSpec, math.big.Int.Set.spec] using wp_Set))

end proof

end Perennial
