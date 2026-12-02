/-
The proof of `syscall.Getenv (its Go model)`.
-/
module

public import Perennial.Spec.syscall.Getenv
public import Perennial.Spec.syscall.envGet
public import Perennial.Spec.internal.gomodel.Choose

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
variable [package_sem : syscall.Assumptions]

theorem syscall.Getenv.wp_proof
    (wp_envGet : syscall.envGet.spec (GF := GF) (hG := hG))
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG)) :
    syscall.Getenv.spec (GF := GF) (hG := hG) := fun key => by
  wp_start
  wp_auto
  wp_apply wp_envGet
  wp_if_destruct
  · wp_apply wp_Choose as %b -
    rw [← Hif]
    iapply HΦ
    ipureintro
    intro h; exact absurd rfl h
  · iapply HΦ
    ipureintro
    intro _; rfl

end proof

end Perennial
