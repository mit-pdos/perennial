/-
The proof of `context.WithValue`.
-/
module

public import Perennial.Spec.context.WithValue
public import Perennial.Spec.internal.reflectlite.TypeOf
public import Perennial.Spec.internal.reflectlite.rtype__Comparable

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

theorem context.WithValue.wp_proof
    (wp_TypeOf : internal.reflectlite.TypeOf.spec (GF := GF) (hG := hG))
    (wp_Comparable : internal.reflectlite.rtype.Comparable.spec (GF := GF) (hG := hG)) :
    context.WithValue.spec (GF := GF) (hG := hG) := by
  intro parent key v n hc
  wp_start as #Hinit
  wp_auto
  wp_apply wp_TypeOf.1 key.ty key.v
  unfold go.tok
  wp_apply wp_Comparable n key.ty null true hc
  wp_alloc q as Hq
  iStructNamed Hq
  ipersist Context
  ipersist key
  ipersist val
  wp_auto
  iapply HΦ
  iframe #

end proof

end Perennial
