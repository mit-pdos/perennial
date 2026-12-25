/-
The proof of `bytes.Buffer.Cap`.
-/
module

public import Perennial.Spec.bytes.Buffer__Cap

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

theorem bytes.Buffer.Cap.wp_proof :
    bytes.Buffer.Cap.spec (GF := GF) (hG := hG) := by
  intro l bs
  wp_start as Hown
  unfold bytes.ownBuffer
  icases Hown with ⟨%b, %all, Hl, Hbuf, Hcap, %Hoff⟩
  ihave %Hlen := ownSlice_len $$ Hbuf
  ihave %Hwf := ownSlice_wf $$ Hbuf
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨bb, off, lr⟩ := b
  simp only at Hoff Hlen Hwf ⊢
  iStructNamed Hl
  wp_auto
  iapply HΦ
  isplitl
  · iexists ⟨bb, off, lr⟩, all
    iframe Hbuf Hcap
    isplitl
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ipureintro
    exact Hoff
  ipureintro
  have h : bs.length ≤ all.length := by rw [Hoff.2.2, List.length_drop]; omega
  word

end proof

end Perennial
