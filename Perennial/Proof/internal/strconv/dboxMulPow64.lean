/-
The proof of `internal.strconv.dboxMulPow64`.
-/
module

public import Perennial.Spec.internal.strconv.dboxMulPow64
public import Perennial.Spec.internal.strconv.umul192Upper128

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

theorem internal.strconv.dboxMulPow64.wp_proof
    (wp_umul192Upper128 : internal.strconv.umul192Upper128.spec (GF := GF) (hG := hG)) :
    internal.strconv.dboxMulPow64.spec (GF := GF) (hG := hG) := by
  intro u phi
  wp_start
  wp_auto
  wp_apply wp_umul192Upper128 as %r1 -
  wp_end

end proof

end Perennial
