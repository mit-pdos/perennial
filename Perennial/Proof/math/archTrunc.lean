/-
The proof of `math.archTrunc`, over its Go model (`goose/model/overlay/math`: `trunc(x)`, or some NaN).
-/
module

public import Perennial.Spec.math.archTrunc
public import Perennial.Spec.math.chooseNaN
public import Perennial.Spec.math.trunc_
public import Perennial.Golang.Theory.FloatInt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode ieee754

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

theorem math.archTrunc.wp_proof
    (wp_chooseNaN : math.chooseNaN.spec (GF := GF) (hG := hG))
    (wp_trunc : math.trunc.spec (GF := GF) (hG := hG)) :
    math.archTrunc.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  (try wp_auto)
  rw [float64Eq_self, Bool.not_not, float64IsNaN_eq]
  wp_if_destruct
  · wp_apply wp_chooseNaN as %y %Hy
    (try wp_auto)
    wp_end
    ipureintro
    rw [Hy, Hif]; rfl
  · wp_apply wp_trunc as %y %Hy
    (try wp_auto)
    wp_end

end proof

end Perennial
