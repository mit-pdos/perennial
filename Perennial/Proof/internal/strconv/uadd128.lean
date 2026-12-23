/-
The proof of `internal.strconv.uadd128`.
-/
module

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

theorem internal.strconv.uadd128.wp_proof :
    internal.strconv.uadd128.spec (GF := GF) (hG := hG) := by
  intro u n
  wp_start
  wp_auto
  wp_if_destruct <;> wp_end

end proof

end Perennial
