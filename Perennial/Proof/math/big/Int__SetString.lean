/- The proof of `math/big.Int.SetString`. -/
module

public import Perennial.Spec.math.big.Int__SetString
public import Perennial.Spec.math.big.Int__setFromScanner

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

theorem math.big.Int.SetString.wp_proof
    (wp_setFromScanner : math.big.Int.setFromScanner.spec (GF := GF) (hG := hG))
    (wp_NewReader : strings.NewReader.spec (GF := GF) (hG := hG))
    (wp_ReadByte : strings.Reader.ReadByte.spec (GF := GF) (hG := hG))
    (wp_UnreadByte : strings.Reader.UnreadByte.spec (GF := GF) (hG := hG)) :
    math.big.Int.SetString.spec (GF := GF) (hG := hG) :=
  math.big.wp_setString (allowed := math.big.ordinaryRadix) wp_setFromScanner wp_NewReader
    wp_ReadByte wp_UnreadByte

end proof

end Perennial
