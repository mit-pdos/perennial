/- The proof of `math/big.Int.UnmarshalText`. -/
module

public import Perennial.Spec.math.big.Int__UnmarshalText
public import Perennial.Spec.math.big.Int__setFromScanner
public import Perennial.Proof.fmt.ErrorfBytes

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

theorem math.big.Int.UnmarshalText.wp_proof
    (wp_setFromScanner : math.big.Int.setFromScanner.spec (GF := GF) (hG := hG))
    (wp_NewReader : bytes.NewReader.spec (GF := GF) (hG := hG))
    (wp_ReadByte : bytes.Reader.ReadByte.spec (GF := GF) (hG := hG))
    (wp_UnreadByte : bytes.Reader.UnreadByte.spec (GF := GF) (hG := hG))
    (wp_IndexByte : internal.stringslite.IndexByte.spec (GF := GF) (hG := hG))
    (wp_newPrinter : fmt.newPrinter.spec (GF := GF) (hG := hG))
    (wp_writeString : fmt.buffer.writeString.spec (GF := GF) (hG := hG))
    (wp_writeByte : fmt.buffer.writeByte.spec (GF := GF) (hG := hG))
    (wp_free : fmt.pp.free.spec (GF := GF) (hG := hG))
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG)) :
    math.big.Int.UnmarshalText.spec (GF := GF) (hG := hG) :=
  math.big.wp_unmarshalText wp_setFromScanner wp_NewReader wp_ReadByte wp_UnreadByte
    (fmt.Errorf.wp_proof_bytes wp_IndexByte wp_newPrinter wp_writeString wp_writeByte wp_free wp_Choose
      wp_ChooseUint64)

end proof

end Perennial
