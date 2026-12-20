/-
The proof of `math.Log2`.
-/
module

public import Perennial.Spec.math.Log2
public import Perennial.Spec.math.log2_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

theorem math.Log2.wp_proof
    (wp_log2 : math.log2.spec (GF := GF) (hG := hG)) :
    math.Log2.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  wp_auto
  wp_apply wp_log2 as %y %hy
  iapply HΦ; ipureintro; exact hy

end proof

end Perennial
