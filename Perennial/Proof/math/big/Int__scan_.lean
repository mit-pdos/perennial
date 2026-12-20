/- The proof of `math/big.Int.scan`. -/
module

public import Perennial.Spec.math.big.Int__scan_
public import Perennial.Spec.math.big.nat__scan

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

theorem math.big.Int.scan.wp_proof
    (wp_scanSign : math.big.scanSign.spec (GF := GF) (hG := hG))
    (wp_scan : math.big.nat.scan.spec (GF := GF) (hG := hG)) :
    math.big.Int.scan.spec (GF := GF) (hG := hG) := math.big.wp_scanInteger wp_scanSign wp_scan

end proof

end Perennial
