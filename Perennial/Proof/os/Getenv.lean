/-
The proof of `os.Getenv`.
-/
module

public import Perennial.Spec.os.Getenv
public import Perennial.Spec.internal.testlog.Getenv
public import Perennial.Spec.syscall.Getenv

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : os.Assumptions]

theorem os.Getenv.wp_proof
    (wp_testlog_Getenv : internal.testlog.Getenv.spec (GF := GF) (hG := hG))
    (wp_syscall_Getenv : syscall.Getenv.spec (GF := GF) (hG := hG)) :
    os.Getenv.spec (GF := GF) (hG := hG) := fun key => by
  wp_start as #Hpkg
  wp_auto
  wp_apply wp_testlog_Getenv $$ [$Hpkg]
  wp_apply wp_syscall_Getenv as %found -
  iapply HΦ
  itrivial

end proof

end Perennial
