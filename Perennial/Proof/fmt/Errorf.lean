/- Specialize the byte-aware proof of fmt.Errorf to arguments without lent slices. -/
module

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
variable [package_sem : fmt.Assumptions]

/-- `Errorf`, from `fmt.Errorf.wp_proof_bytes` with nothing lent. -/
theorem fmt.Errorf.wp_proof
    (wp_IndexByte : internal.stringslite.IndexByte.spec (GF := GF) (hG := hG))
    (wp_newPrinter : fmt.newPrinter.spec (GF := GF) (hG := hG))
    (wp_writeString : fmt.buffer.writeString.spec (GF := GF) (hG := hG))
    (wp_writeByte : fmt.buffer.writeByte.spec (GF := GF) (hG := hG))
    (wp_free : fmt.pp.free.spec (GF := GF) (hG := hG))
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG)) :
    fmt.Errorf.spec (GF := GF) (hG := hG) := by
  intro format args_sl xs dq
  iintro %Φ ⟨#Hpkg, Hsl, Hok⟩ HΦ
  ihave Hown := fmt.bytesOwn_none (GF := GF) (DFrac.own 1) xs
  iapply (fmt.Errorf.wp_proof_bytes wp_IndexByte wp_newPrinter wp_writeString wp_writeByte wp_free wp_Choose
    wp_ChooseUint64 (fun _ => none) (DFrac.own 1) format args_sl xs dq) $$ [Hsl Hown Hok]
  · isplitr
    · iexact Hpkg
    isplitl [Hsl]
    · iexact Hsl
    isplitl [Hown]
    · iexact Hown
    iapply fmt.argsOkB_of_argsOk
    iexact Hok
  inext
  iintro %err ⟨Hsl, -, %s, %Hs, Herr⟩
  iapply HΦ
  iframe
  ipureintro
  exact Hs.toSprintfOut

end proof

end Perennial
