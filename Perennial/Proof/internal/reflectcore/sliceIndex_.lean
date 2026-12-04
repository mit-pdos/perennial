/-
The proof of `internal.reflectcore.sliceIndex`.
-/
module

public import Perennial.Spec.internal.reflectcore.sliceIndex_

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

theorem internal.reflectcore.sliceIndex.wp_proof :
    internal.reflectcore.sliceIndex.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ q dq s i hi hlt
  wp_start as Hq
  wp_auto
  simp only [hi, hlt, and_self, ↓reduceIte]
  wp_auto
  iapply HΦ
  iexact Hq

end proof

end Perennial
