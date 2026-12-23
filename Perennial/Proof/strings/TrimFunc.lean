/-
The proof of `strings.TrimFunc`.
-/
module

public import Perennial.Spec.strings.TrimFunc
public import Perennial.Spec.strings.TrimLeftFunc
public import Perennial.Spec.strings.TrimRightFunc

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

theorem strings.TrimFunc.wp_proof
    (wp_TrimLeftFunc : strings.TrimLeftFunc.spec (GF := GF) (hG := hG))
    (wp_TrimRightFunc : strings.TrimRightFunc.spec (GF := GF) (hG := hG)) :
    strings.TrimFunc.spec (GF := GF) (hG := hG) := by
  intro s f p R
  wp_start as ⟨#Hf, HR⟩
  wp_auto
  wp_apply wp_TrimLeftFunc s f p R $$ [$Hf $HR] as HR
  wp_apply wp_TrimRightFunc _ f p R $$ [$Hf $HR] as HR
  unfold strings.trimPred
  iapply HΦ
  iframe HR

end proof

end Perennial
