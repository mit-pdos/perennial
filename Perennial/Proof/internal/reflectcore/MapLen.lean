/-
The proof of `internal.reflectcore.MapLen`.
-/
module

public import Perennial.Spec.internal.reflectcore.MapLen
public import Perennial.Spec.internal.reflectcore.mapLen_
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

theorem internal.reflectcore.MapLen.wp_proof
    (wp_mapLen : internal.reflectcore.mapLen.spec (GF := GF) (hG := hG)) :
    internal.reflectcore.MapLen.spec (GF := GF) (hG := hG) := by
  intro K V _ _ _ _ _ Kt Vt vk ve m dq E
  wp_start as Hm
  wp_apply wp_FuncResolveAt_pair (go.Shape.deref go.Shape.self) (go.Shape.deref go.Shape.self)
    _ _ _ _ _ [Kt] [Vt] rfl rfl
  simp only [List.cons_append, List.nil_append]
  rw [show (go!"internal/reflectcore.mapLen" : GoString) = mapLen from rfl]
  wp_apply wp_mapLen Kt Vt m dq E $$ [$Hm] as Hm
  iapply HΦ
  iexact Hm

end proof

end Perennial
