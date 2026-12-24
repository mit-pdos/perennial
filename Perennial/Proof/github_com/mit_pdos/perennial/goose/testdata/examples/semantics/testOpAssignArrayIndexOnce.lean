/-
The proof of `testOpAssignArrayIndexOnce` (a goose semantics test, `evalorder.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testOpAssignArrayIndexOnce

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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testOpAssignArrayIndexOnce.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testOpAssignArrayIndexOnce.spec (GF := GF) (hG := hG) := by
  semantics_auto
  icases array_acc (GF := GF) _ (sint.Z (0 : w64)) _ _ _ (W64 100) (by decide) rfl $$ a with ⟨Ha, a⟩
  steps
  ihave a := a $$ Ha
  icases array_acc (GF := GF) _ (sint.Z (W64 0)) _ _ _ (W64 110) (by decide) rfl $$ a with ⟨Ha, a⟩
  steps
  ihave a := a $$ Ha
  icases array_acc (GF := GF) _ (sint.Z (W64 1)) _ _ _ (W64 200) (by decide) rfl $$ a with ⟨Ha, a⟩
  steps
  iexact HΦ

end proof

end Perennial
