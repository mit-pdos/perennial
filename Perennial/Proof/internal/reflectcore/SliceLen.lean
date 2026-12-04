/-
The proof of `internal.reflectcore.SliceLen`.
-/
module

public import Perennial.Spec.internal.reflectcore.SliceLen
public import Perennial.Spec.internal.reflectcore.sliceLen_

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

theorem internal.reflectcore.SliceLen.wp_proof
    (wp_sliceLen : internal.reflectcore.sliceLen.spec (GF := GF) (hG := hG)) :
    internal.reflectcore.SliceLen.spec (GF := GF) (hG := hG) := by
  intro T v q dq s
  wp_start as Hq
  wp_apply wp_FuncResolveAt (go.Shape.deref go.Shape.self) _ _ _ [T] rfl
  rw [show (go!"internal/reflectcore.sliceLen" : GoString) = sliceLen from rfl]
  wp_apply wp_sliceLen T q dq s $$ [$Hq] as Hq
  iapply HΦ
  iexact Hq

end proof

end Perennial
