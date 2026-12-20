/- The proof of `math/big.Int.Quo`. -/
module

public import Perennial.Spec.math.big.Int__Quo
public import Perennial.Proof.math.big.TruncatedDivision
public import Perennial.Spec.math.big.nat__div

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

theorem math.big.Int.Quo.wp_proof
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG)) :
    math.big.Int.Quo.spec (GF := GF) (hG := hG) :=
  math.big.wp_quotient wp_div

end proof

end Perennial
