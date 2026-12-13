/-
The proof of `testSliceNonIntBounds` (a goose semantics test, `slices.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSliceNonIntBounds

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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSliceNonIntBounds.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSliceNonIntBounds.spec (GF := GF) (hG := hG) := by
  semantics_auto
  -- `w[0]` reads the array's element 1 (`w := a[lo:]`, `lo = 1`)
  simp only [sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
  icases array_acc (GF := GF) _ (sint.Z (W64 (uint.Z (W32 1)))) _ _ _ (W64 2) (by decide) rfl $$ a
    with ⟨Ha1, a⟩
  steps
  iexact HΦ

end proof

end Perennial
