/-
The proof of `internal.reflectcore.SliceGrow`.
-/
module

public import Perennial.Spec.internal.reflectcore.SliceGrow
public import Perennial.Spec.internal.reflectcore.sliceGrow_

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

theorem internal.reflectcore.SliceGrow.wp_proof
    (wp_sliceGrow : internal.reflectcore.sliceGrow.spec (GF := GF) (hG := hG)) :
    internal.reflectcore.SliceGrow.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ v q s xs n hn hgt hov
  wp_start as H
  wp_apply wp_FuncResolveAt (go.Shape.deref go.Shape.self) _ _ _ [T] rfl
  rw [show (go!"internal/reflectcore.sliceGrow" : GoString) = sliceGrow from rfl]
  wp_apply wp_sliceGrow (V := V) q s xs n hn hgt hov $$ [$H] as %s' H
  iapply HΦ
  iexact H

end proof

end Perennial
