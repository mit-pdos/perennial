/-
The proof of `internal.reflectcore.TypeKey`.
-/
module

public import Perennial.Spec.internal.reflectcore.TypeKey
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

theorem internal.reflectcore.TypeKey.wp_proof :
    internal.reflectcore.TypeKey.spec (GF := GF) (hG := hG) := fun T l v h => by
  wp_start
  wp_apply wp_TypeQuery "TypeQuery.key" .key rfl T l (W64 0) v h
  iapply HΦ
  itrivial

end proof

end Perennial
