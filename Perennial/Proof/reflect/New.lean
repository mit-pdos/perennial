/-
The proof of `reflect.New`.
-/
module

public import Perennial.Spec.reflect.New
public import Perennial.Spec.reflect.typeTok
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.Alloc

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

theorem reflect.New.wp_proof
    (wp_typeTok : reflect.typeTok.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_Alloc : internal.reflectcore.Alloc.spec (GF := GF) (hG := hG)) :
    reflect.New.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _
  wp_start as #Hinit
  try wp_auto
  wp_apply wp_typeTok T
  try wp_auto
  unfold go.tok
  wp_apply wp_PtrTok
  wp_apply wp_Alloc (V := V) as %p Hp
  unfold go.tok
  iapply HΦ
  iexact Hp

end proof

end Perennial
