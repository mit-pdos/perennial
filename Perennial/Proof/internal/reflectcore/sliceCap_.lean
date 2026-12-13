/-
The proof of `internal.reflectcore.sliceCap`.
-/
module

public import Perennial.Spec.internal.reflectcore.sliceCap_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.sliceCap.wp_proof :
    internal.reflectcore.sliceCap.spec (GF := GF) (hG := hG) := by
  intro T q dq s
  wp_start as Hq
  wp_auto
  iapply HΦ
  iexact Hq

end proof

end Perennial
