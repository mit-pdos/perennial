/-
The proof of `internal.strconv.dboxParity64`.
-/
module

public import Perennial.Spec.internal.strconv.dboxParity64
public import Perennial.Spec.internal.strconv.umul192Lower128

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

theorem internal.strconv.dboxParity64.wp_proof
    (wp_umul192Lower128 : internal.strconv.umul192Lower128.spec (GF := GF) (hG := hG)) :
    internal.strconv.dboxParity64.spec (GF := GF) (hG := hG) := by
  intro mant2 phi beta ⟨h1, h2⟩
  wp_start
  wp_auto
  wp_apply wp_umul192Lower128 as %r1 -
  repeat (first | (wp_apply wp_shiftCount_int _ $$ []; · ipureintro; word) | wp_auto)
  wp_end

end proof

end Perennial
