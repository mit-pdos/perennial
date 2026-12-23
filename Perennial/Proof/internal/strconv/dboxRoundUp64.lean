/-
The proof of `internal.strconv.dboxRoundUp64`.
-/
module

public import Perennial.Spec.internal.strconv.dboxRoundUp64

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

theorem internal.strconv.dboxRoundUp64.wp_proof :
    internal.strconv.dboxRoundUp64.spec (GF := GF) (hG := hG) := by
  intro phi beta ⟨h1, h2⟩
  wp_start
  repeat (first | (wp_apply wp_shiftCount_int _ $$ []; · ipureintro; word) | wp_auto)
  wp_end

end proof

end Perennial
