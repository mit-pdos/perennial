/-
The proof of `reflect.PointerTo`.
-/
module

public import Perennial.Spec.reflect.PointerTo
public import Perennial.Spec.reflect.typeTok
public import Perennial.Spec.reflect.toRType
public import Perennial.Spec.internal.reflectcore.PtrTok

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem reflect.PointerTo.wp_proof
    (wp_typeTok : reflect.typeTok.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_toRType : reflect.toRType.spec (GF := GF) (hG := hG)) :
    reflect.PointerTo.spec (GF := GF) (hG := hG) := fun T => by
  wp_start as #Hinit
  wp_auto
  wp_apply wp_typeTok T
  unfold go.tok
  wp_apply wp_PtrTok
  wp_apply wp_toRType
  unfold go.tok
  iapply HΦ
  itrivial

end proof

end Perennial
