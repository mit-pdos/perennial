/-
The proof of `internal.strconv.mulLog10_2MinusLog10_4Over3`.
-/
module

public import Perennial.Spec.internal.strconv.mulLog10_2MinusLog10_4Over3

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

theorem internal.strconv.mulLog10_2MinusLog10_4Over3.wp_proof :
    internal.strconv.mulLog10_2MinusLog10_4Over3.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  wp_auto
  unfold log10_2m
  wp_end

end proof

end Perennial
