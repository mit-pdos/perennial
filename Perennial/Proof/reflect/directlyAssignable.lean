/-
The proof of `reflect.directlyAssignable`.
-/
module

public import Perennial.Spec.reflect.directlyAssignable
public import Perennial.Spec.reflect.tokIdent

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

theorem reflect.directlyAssignable.wp_proof
    (wp_tokIdent : reflect.tokIdent.spec (GF := GF) (hG := hG)) :
    reflect.directlyAssignable.spec (GF := GF) (hG := hG) := by
  intro T hid
  wp_start as #Hinit
  try wp_auto
  wp_apply wp_tokIdent T hid
  try wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
