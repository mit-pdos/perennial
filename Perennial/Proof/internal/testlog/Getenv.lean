/-
The proof of `internal.testlog.Getenv`.
-/
module

public import Perennial.Spec.internal.testlog.Getenv
public import Perennial.Spec.internal.testlog.Logger

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.testlog.Assumptions]

theorem internal.testlog.Getenv.wp_proof
    (wp_Logger : internal.testlog.Logger.spec (GF := GF) (hG := hG)) :
    internal.testlog.Getenv.spec (GF := GF) (hG := hG) := fun name => by
  wp_start as #Hpkg
  wp_auto
  wp_apply wp_Logger $$ [$Hpkg]
  iapply HΦ
  itrivial

end proof

end Perennial
