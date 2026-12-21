/- The proof of `math/big.Int.Div`. -/
module

public import Perennial.Spec.math.big.Int__Div
public import Perennial.Proof.math.big.EuclideanDivision
public import Perennial.Spec.math.big.Int__QuoRem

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

theorem math.big.Int.Div.wp_proof
    (wp_QuoRem : math.big.Int.QuoRem.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.Div.spec (GF := GF) (hG := hG) :=
  math.big.wp_euclideanDiv wp_QuoRem wp_cmp wp_add wp_sub

end proof

end Perennial
