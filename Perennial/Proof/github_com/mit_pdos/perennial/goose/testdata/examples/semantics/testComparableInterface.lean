/-
The proof of `testComparableInterface` (a goose semantics test, `generic_interface.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testComparableInterface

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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testComparableInterface.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testComparableInterface.spec (GF := GF) (hG := hG) := by
  semantics_auto
  by_cases h : o1_ptr = o2_ptr
  · subst h
    iexfalso
    rw [typedPointsto_unseal_eq o1_ptr (_ : namedObject)]
    simp only [TypedPointsto.typedPointstoDef]
    icases o1 with ⟨⟨_, H1, _⟩, _⟩
    icases o2 with ⟨⟨_, H2, _⟩, _⟩
    iapply w64_pointsto_excl
    iframe
  · simp only [h, decide_false]
    steps
    iexact HΦ

end proof

end Perennial
