/-
The proof of `log.Fatalf`.
-/
module

public import Perennial.Spec.log.Fatalf
public import Perennial.Spec.internal.gomodel.Exit

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

theorem log.Fatalf.wp_proof
    (wp_Exit : internal.gomodel.Exit.spec (GF := GF) (hG := hG)) :
    log.Fatalf.spec (GF := GF) (hG := hG) := by
  intro format v
  wp_start as Hinit
  wp_auto
  wp_apply wp_Exit as %hf
  exact hf.elim

end proof

end Perennial
