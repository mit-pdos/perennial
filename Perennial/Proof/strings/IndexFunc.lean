/-
The proof of `strings.IndexFunc`.
-/
module

public import Perennial.Spec.strings.IndexFunc
public import Perennial.Spec.strings.indexFunc_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

theorem strings.IndexFunc.wp_proof
    (wp_indexFunc : strings.indexFunc.spec (GF := GF) (hG := hG)) :
    strings.IndexFunc.spec (GF := GF) (hG := hG) := by
  intro s f p R
  wp_start as ⟨#Hf, HR⟩
  wp_auto
  wp_apply wp_indexFunc s f true p R $$ [HR] as ⟨%Hlt, HR⟩
  · iframe Hf HR
  simp only [beq_true] at Hlt ⊢
  iapply HΦ
  iframe HR
  ipureintro; exact Hlt

end proof

end Perennial
