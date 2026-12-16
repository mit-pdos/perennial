/- The proof of `math/big.Int.scaleDenom`. -/
module

public import Perennial.Spec.math.big.Int__scaleDenom
public import Perennial.Proof.math.big.Denominator
public import Perennial.Spec.math.big.nat__mul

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

theorem math.big.Int.scaleDenom.wp_proof
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (mul : math.big.nat.mul.spec (GF := GF) (hG := hG)) :
    math.big.Int.scaleDenom.spec (GF := GF) (hG := hG) :=
  math.big.wp_scaleDenom set mul

end proof

end Perennial
