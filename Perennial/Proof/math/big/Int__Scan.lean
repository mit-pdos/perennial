/- The proof of `math/big.Int.Scan`. -/
module

public import Perennial.Spec.math.big.Int__Scan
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

theorem math.big.Int.Scan.wp_proof
    (wp_scan : math.big.Int.scan.spec (GF := GF) (hG := hG))
    (wp_ReadByte : math.big.byteReader.ReadByte.spec (GF := GF) (hG := hG))
    (wp_UnreadByte : math.big.byteReader.UnreadByte.spec (GF := GF) (hG := hG))
    (wp_New : errors.New.spec (GF := GF) (hG := hG)) :
    math.big.Int.Scan.spec (GF := GF) (hG := hG) :=
  math.big.wp_Scan (allowed := math.big.ordinaryRadix) wp_scan wp_ReadByte wp_UnreadByte wp_New

end proof

end Perennial
