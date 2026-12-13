/-
The proof of `internal.gomodel.syscallExit` (its trusted model, `AngelicExit`).
-/
module

public import Perennial.Spec.internal.gomodel.syscallExit

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.gomodel.Assumptions]

theorem internal.gomodel.syscallExit.wp_proof :
    internal.gomodel.syscallExit.spec (GF := GF) (hG := hG) := fun code => by
  wp_start
  iapply wp_AngelicExit

end proof

end Perennial
