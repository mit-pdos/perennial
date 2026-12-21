/- The proof of `math/big.Int.MulRange`. -/
module

public import Perennial.Spec.math.big.Int__MulRange
public import Perennial.Proof.math.big.MultiplyRange
public import Perennial.Spec.math.big.nat__mulRange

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

theorem math.big.Int.MulRange.wp_proof
    (set : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (prod : math.big.nat.mulRange.spec (GF := GF) (hG := hG)) :
    math.big.Int.MulRange.spec (GF := GF) (hG := hG) :=
  math.big.wp_int_range set prod

end proof

end Perennial
