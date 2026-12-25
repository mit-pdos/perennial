/-
The proof of `strings.LastIndexByte`.
-/
module

public import Perennial.Spec.strings.LastIndexByte

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

theorem strings.LastIndexByte.wp_proof
    (wp_LastIndexByteString : internal.bytealg.LastIndexByteString.spec (GF := GF) (hG := hG)) :
    strings.LastIndexByte.spec (GF := GF) (hG := hG) := by
  intro s c
  wp_start
  wp_auto
  wp_apply wp_LastIndexByteString as %Hs
  iapply HΦ
  ipureintro
  exact Hs

end proof

end Perennial
