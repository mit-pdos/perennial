/- The proof of `math/big.Int.Mul`. -/
module

public import Perennial.Spec.math.big.Int__Mul
public import Perennial.Proof.math.big.IntegerProduct
public import Perennial.Spec.math.big.Int__mul_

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

theorem math.big.Int.Mul.wp_proof
    (mul : math.big.Int.mul.spec (GF := GF) (hG := hG)) :
    math.big.Int.Mul.spec (GF := GF) (hG := hG) :=
  math.big.wp_publicMul mul

end proof

end Perennial
