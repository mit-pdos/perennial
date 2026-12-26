/-
The proof of `runtime.processors`.
-/
module

public import Perennial.Spec.internal.gomodel.Choose
public import Perennial.Spec.internal.gomodel.ChooseUint64
public import Perennial.Spec.runtime.processors

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : runtime.Assumptions]

theorem runtime.processors.wp_proof
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG)) :
    runtime.processors.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply wp_Choose as %c -
  rcases c with _ | _
  · wp_auto
    iapply HΦ
    itrivial
  · wp_auto
    wp_apply wp_ChooseUint64 as %k -
    iapply HΦ
    itrivial

end proof

end Perennial
