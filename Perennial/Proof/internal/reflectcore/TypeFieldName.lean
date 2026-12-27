/-
The proof of `internal.reflectcore.TypeFieldName`.
-/
module

public import Perennial.Spec.internal.reflectcore.TypeFieldName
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

theorem internal.reflectcore.TypeFieldName.wp_proof :
    internal.reflectcore.TypeFieldName.spec (GF := GF) (hG := hG) := fun T l i v h => by
  wp_start
  wp_apply wp_TypeQuery "TypeQuery.fieldName" .fieldName rfl T l i v h
  iapply HΦ
  itrivial

end proof

end Perennial
