/-
The proof of `internal.strconv.umul128Upper64`.
-/
module

public import Perennial.Spec.internal.strconv.umul128Upper64
public import Perennial.Spec.internal.strconv.umul64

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

theorem internal.strconv.umul128Upper64.wp_proof
    (wp_umul64 : internal.strconv.umul64.spec (GF := GF) (hG := hG)) :
    internal.strconv.umul128Upper64.spec (GF := GF) (hG := hG) := by
  intro x y
  wp_start
  wp_auto
  wp_apply wp_umul64 as %r1 -
  wp_apply wp_umul64 as %r2 -
  wp_apply wp_umul64 as %r3 -
  wp_apply wp_umul64 as %r4 -
  wp_end

end proof

end Perennial
