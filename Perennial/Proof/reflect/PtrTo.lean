/-
The proof of `reflect.PtrTo`.
-/
module

public import Perennial.Spec.reflect.PtrTo
public import Perennial.Spec.reflect.PointerTo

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

theorem reflect.PtrTo.wp_proof
    (wp_PointerTo : reflect.PointerTo.spec (GF := GF) (hG := hG)) :
    reflect.PtrTo.spec (GF := GF) (hG := hG) := fun T => by
  wp_start as #Hinit
  wp_auto
  wp_apply wp_PointerTo T
  iapply HΦ
  itrivial

end proof

end Perennial
