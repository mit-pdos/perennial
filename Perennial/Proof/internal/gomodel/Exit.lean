/-
The proof of `internal.gomodel.Exit`.
-/
module

public import Perennial.Spec.internal.gomodel.Exit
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

theorem internal.gomodel.Exit.wp_proof
    (wp_syscallExit : internal.gomodel.syscallExit.spec (GF := GF) (hG := hG)) :
    internal.gomodel.Exit.spec (GF := GF) (hG := hG) := fun code => by
  wp_start
  wp_auto
  wp_apply wp_syscallExit as Hf
  iexfalso
  iexact Hf

end proof

end Perennial
