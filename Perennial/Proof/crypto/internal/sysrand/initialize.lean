/-
The proof of `crypto.internal.sysrand.initialize'`.
-/
module

public import Perennial.Spec.crypto.internal.sysrand.initialize
public import Perennial.Spec.syscall.initialize
public import Perennial.Spec.internal.gomodel.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.sysrand.Assumptions]

theorem crypto.internal.sysrand.initialize'.wp_proof
    (wp_gomodel_initialize : internal.gomodel.initialize'.spec (GF := GF) (hG := hG))
    (wp_syscall_initialize : syscall.initialize'.spec (GF := GF) (hG := hG)) :
    crypto.internal.sysrand.initialize'.spec (GF := GF) (hG := hG) := by
  intro get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_syscall_initialize _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hsyscall⟩
  wp_apply wp_gomodel_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Hgomodel⟩
  iframe Hown
  is_pkg_init_finish

end proof

end Perennial
