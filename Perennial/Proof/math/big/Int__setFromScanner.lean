/- The proof of `math/big.Int.setFromScanner`. -/
module

public import Perennial.Spec.math.big.Int__setFromScanner
public import Perennial.Spec.math.big.Int__scan_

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

theorem math.big.Int.setFromScanner.wp_proof
    (wp_scan : math.big.Int.scan.spec (GF := GF) (hG := hG)) :
    math.big.Int.setFromScanner.spec (GF := GF) (hG := hG) := math.big.wp_readInteger wp_scan

end proof

end Perennial
