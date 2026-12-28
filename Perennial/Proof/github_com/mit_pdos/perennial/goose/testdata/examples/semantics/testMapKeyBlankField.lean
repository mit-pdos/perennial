/-
The proof of `testMapKeyBlankField` (a goose semantics test, `map_keys.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapKeyBlankField
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.MapKeyBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open github_com.mit_pdos.perennial.goose.testdata.examples.semantics
open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapKeyBlankField.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapKeyBlankField.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  repeat map_key_step
  wp_apply wp_slice_literal (V := w64) []
  isplitr
  · ipureintro; rfl
  iintro %sl -
  repeat map_key_step
  iapply HΦ

end proof

end Perennial
