/- The proof of `math/big.nat.mulRange`. -/
module

public import Perennial.Spec.math.big.nat__mulRange
public import Perennial.Proof.math.big.MultiplyRange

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

theorem math.big.nat.mulRange.wp_proof
    (set : math.big.nat.setUint64.spec (GF := GF) (hG := hG))
    (get : math.big.getStack.spec (GF := GF) (hG := hG))
    (free : math.big.stack.free.spec (GF := GF) (hG := hG))
    (mul : math.big.nat.mul.spec (GF := GF) (hG := hG)) :
    math.big.nat.mulRange.spec (GF := GF) (hG := hG) :=
  math.big.wp_magnitudeRange set get free mul

end proof

end Perennial
