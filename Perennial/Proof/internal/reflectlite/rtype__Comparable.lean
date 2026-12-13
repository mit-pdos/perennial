/-
The proof of `internal.reflectlite.rtype.Comparable`.
-/
module

public import Perennial.Spec.internal.reflectlite.rtype__Comparable
public import Perennial.Spec.internal.reflectlite.isComparable

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectlite.Assumptions]

theorem internal.reflectlite.rtype.Comparable.wp_proof
    (wp_isComparable : internal.reflectlite.isComparable.spec (GF := GF) (hG := hG)) :
    internal.reflectlite.rtype.Comparable.spec (GF := GF) (hG := hG) := by
  intro n T l b h
  wp_start as #Hinit
  wp_auto
  wp_apply wp_isComparable n T l b h
  iapply HΦ
  itrivial

end proof

end Perennial
