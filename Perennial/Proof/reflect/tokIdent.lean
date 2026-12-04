/-
The proof of `reflect.tokIdent`.
-/
module

public import Perennial.Spec.reflect.tokIdent
public import Perennial.Spec.internal.reflectcore.TypeIdentByName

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

theorem reflect.tokIdent.wp_proof
    (wp_TypeIdentByName : internal.reflectcore.TypeIdentByName.spec (GF := GF) (hG := hG)) :
    reflect.tokIdent.spec (GF := GF) (hG := hG) := by
  intro T hid
  wp_start as #Hinit
  try wp_auto
  unfold go.tok
  wp_apply wp_TypeIdentByName T null
  rw [hid]
  try wp_auto
  iapply HΦ
  itrivial

end proof

end Perennial
