/-
The proof of `internal.strconv.umul192Upper128`.
-/
module

public import Perennial.Spec.internal.strconv.umul192Upper128
public import Perennial.Spec.internal.strconv.umul128
public import Perennial.Spec.internal.strconv.umul128Upper64
public import Perennial.Spec.internal.strconv.uadd128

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

theorem internal.strconv.umul192Upper128.wp_proof
    (wp_umul128 : internal.strconv.umul128.spec (GF := GF) (hG := hG))
    (wp_umul128Upper64 : internal.strconv.umul128Upper64.spec (GF := GF) (hG := hG))
    (wp_uadd128 : internal.strconv.uadd128.spec (GF := GF) (hG := hG)) :
    internal.strconv.umul192Upper128.spec (GF := GF) (hG := hG) := by
  intro x y
  wp_start
  wp_auto
  wp_apply wp_umul128
  wp_apply wp_umul128Upper64 as %r2 -
  wp_apply wp_uadd128 as %r3 -
  wp_end

end proof

end Perennial
