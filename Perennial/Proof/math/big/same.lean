/-
The proof of `math/big.same`.
-/
module

public import Perennial.Spec.math.big.same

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

theorem math.big.same.wp_proof :
    math.big.same.spec (GF := GF) (hG := hG) := fun x y => by
  wp_start as -
  wp_auto
  wp_if_destruct
  · have hx := Hif
    wp_if_destruct
    · repeat (rw [ite_eq_left (by word)]; wp_auto)
      simp only [sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
      have hp : 0 < sint.Z x.len := Hif
      simp only [hp, true_and]
      simp only [hx, true_and]
      iapply HΦ
      itrivial
    rw [decide_eq_false (by intro h; exact Hif h.2.1)]
    iapply HΦ
    itrivial
  rw [decide_eq_false (by intro h; exact Hif h.1)]
  iapply HΦ
  itrivial

end proof

end Perennial
