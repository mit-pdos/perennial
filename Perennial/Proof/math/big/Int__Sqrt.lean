/- The proof of `math/big.Int.Sqrt`. -/
module

public import Perennial.Spec.math.big.Int__Sqrt
public import Perennial.Proof.math.big.IntegerRoot
public import Perennial.Spec.math.big.nat__sqrt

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

theorem math.big.Int.Sqrt.wp_proof
    (wp_sqrt : math.big.nat.sqrt.spec (GF := GF) (hG := hG)) :
    math.big.Int.Sqrt.spec (GF := GF) (hG := hG) :=
  math.big.wp_integerRoot wp_sqrt

end proof

end Perennial
