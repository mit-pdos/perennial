/-
The proof of `internal.reflectcore.TypeFieldEmbedded`.
-/
module

public import Perennial.Spec.internal.reflectcore.TypeFieldEmbedded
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

theorem internal.reflectcore.TypeFieldEmbedded.wp_proof :
    internal.reflectcore.TypeFieldEmbedded.spec (GF := GF) (hG := hG) := fun T l i v h => by
  wp_start
  wp_apply wp_TypeQuery "TypeQuery.fieldEmbedded" .fieldEmbedded rfl T l i v h
  iapply HΦ
  itrivial

end proof

end Perennial
