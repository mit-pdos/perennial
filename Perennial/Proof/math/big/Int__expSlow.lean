/- The proof of `math/big.Int.expSlow`. -/
module

public import Perennial.Spec.math.big.Int__expSlow
public import Perennial.Spec.math.big.Int__exp_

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

theorem math.big.Int.expSlow.wp_proof
    (wp_exp : math.big.Int.exp.spec (GF := GF) (hG := hG)) :
    math.big.Int.expSlow.spec (GF := GF) (hG := hG) :=
  math.big.wp_expSlow wp_exp

end proof

end Perennial
