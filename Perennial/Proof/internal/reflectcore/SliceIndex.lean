/-
The proof of `internal.reflectcore.SliceIndex`.
-/
module

public import Perennial.Spec.internal.reflectcore.SliceIndex
public import Perennial.Spec.internal.reflectcore.sliceIndex_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.SliceIndex.wp_proof
    (wp_sliceIndex : internal.reflectcore.sliceIndex.spec (GF := GF) (hG := hG)) :
    internal.reflectcore.SliceIndex.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ v q dq s i hi hlt
  wp_start as Hq
  wp_apply wp_FuncResolveAt (go.Shape.deref go.Shape.self) _ _ _ [T] rfl
  rw [show (go!"internal/reflectcore.sliceIndex" : GoString) = sliceIndex from rfl]
  wp_apply wp_sliceIndex (V := V) q dq s i hi hlt $$ [$Hq] as Hq
  iapply HΦ
  iexact Hq

end proof

end Perennial
