/-
The proof of `internal.strconv.umul128`.
-/
module

public import Perennial.Spec.internal.strconv.umul128
public import Perennial.Spec.math.bits.Mul64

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

theorem internal.strconv.umul128.wp_proof
    (wp_Mul64 : math.bits.Mul64.spec (GF := GF) (hG := hG)) :
    internal.strconv.umul128.spec (GF := GF) (hG := hG) := by
  intro x y
  wp_start
  wp_auto
  wp_apply wp_Mul64
  wp_end

end proof

end Perennial
