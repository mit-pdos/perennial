/-
The proof of `internal.reflectcore.SliceSetLen`.
-/
module

public import Perennial.Spec.internal.reflectcore.SliceSetLen
public import Perennial.Spec.internal.reflectcore.sliceSetLen_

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

theorem internal.reflectcore.SliceSetLen.wp_proof
    (wp_sliceSetLen : internal.reflectcore.sliceSetLen.spec (GF := GF) (hG := hG)) :
    internal.reflectcore.SliceSetLen.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ v q s n hn hc
  wp_start as Hq
  wp_apply wp_FuncResolveAt (go.Shape.deref go.Shape.self) _ _ _ [T] rfl
  rw [show (go!"internal/reflectcore.sliceSetLen" : GoString) = sliceSetLen from rfl]
  wp_apply wp_sliceSetLen (V := V) q s n hn hc $$ [$Hq] as Hq
  iapply HΦ
  iexact Hq

end proof

end Perennial
