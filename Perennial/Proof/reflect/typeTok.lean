/-
The proof of `reflect.typeTok`.
-/
module

public import Perennial.Spec.reflect.typeTok
public import Perennial.Proof.internal.reflectlite.Base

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

theorem reflect.typeTok.wp_proof :
    reflect.typeTok.spec (GF := GF) (hG := hG) := by
  intro T
  wp_start as #Hinit
  try wp_auto
  wp_meths
  iapply HΦ
  itrivial

end proof

end Perennial
