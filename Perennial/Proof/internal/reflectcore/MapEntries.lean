/-
The proof of `internal.reflectcore.MapEntries`.
-/
module

public import Perennial.Spec.internal.reflectcore.MapEntries
public import Perennial.Spec.internal.reflectcore.mapEntries_
public import Perennial.Golang.Theory.Reflect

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

theorem internal.reflectcore.MapEntries.wp_proof
    (wp_mapEntries : internal.reflectcore.mapEntries.spec (GF := GF) (hG := hG)) :
    internal.reflectcore.MapEntries.spec (GF := GF) (hG := hG) := by
  intro K V _ _ _ _ _ _ _ Kt Vt _ _ vk ve m dq E
  wp_start as Hm
  wp_apply wp_FuncResolveAt_pair (go.Shape.deref go.Shape.self) (go.Shape.deref go.Shape.self)
    _ _ _ _ _ [Kt] [Vt] rfl rfl
  simp only [List.cons_append, List.nil_append]
  rw [show (go!"internal/reflectcore.mapEntries" : GoString) = mapEntries from rfl]
  wp_apply wp_mapEntries Kt Vt m dq E $$ [$Hm] as %ks %vs %es H
  iapply HΦ
  iexact H

end proof

end Perennial
