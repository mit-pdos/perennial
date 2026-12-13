/-
The proof of `internal.reflectcore.MakeSliceAt`.
-/
module

public import Perennial.Spec.internal.reflectcore.MakeSliceAt
public import Perennial.Spec.internal.reflectcore.makeSlice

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

theorem internal.reflectcore.MakeSliceAt.wp_proof
    (wp_makeSlice : internal.reflectcore.makeSlice.spec (GF := GF) (hG := hG)) :
    internal.reflectcore.MakeSliceAt.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ v n c hn hc
  wp_start
  wp_apply wp_FuncResolveAt (go.Shape.deref go.Shape.self) _ _ _ [T] rfl
  rw [show (go!"internal/reflectcore.makeSlice" : GoString) = makeSlice from rfl]
  wp_apply wp_makeSlice (V := V) n c hn hc as %sl H
  iapply HΦ
  iexact H

end proof

end Perennial
