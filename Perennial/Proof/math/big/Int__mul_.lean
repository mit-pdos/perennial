/- The proof of `math/big.Int.mul`. -/
module

public import Perennial.Spec.math.big.Int__mul_
public import Perennial.Proof.math.big.IntegerProduct
public import Perennial.Spec.math.big.nat__mul
public import Perennial.Spec.math.big.nat__sqr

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

theorem math.big.Int.mul.wp_proof
    (mul : math.big.nat.mul.spec (GF := GF) (hG := hG))
    (sqr : math.big.nat.sqr.spec (GF := GF) (hG := hG)) :
    math.big.Int.mul.spec (GF := GF) (hG := hG) :=
  math.big.wp_signedMul mul sqr

end proof

end Perennial
