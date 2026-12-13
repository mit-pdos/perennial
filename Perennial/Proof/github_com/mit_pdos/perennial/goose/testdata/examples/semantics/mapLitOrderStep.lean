/-
The proof of `mapLitOrderStep` (a goose semantics test, `maps.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.mapLitOrderStep

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.mapLitOrderStep.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.mapLitOrderStep.spec (GF := GF) (hG := hG) := by
  intro seq_ptr s v
  wp_start as Hseq
  wp_auto
  iapply HΦ
  iframe Hseq

end proof

end Perennial
