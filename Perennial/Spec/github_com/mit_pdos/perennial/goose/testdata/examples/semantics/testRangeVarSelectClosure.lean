/-
`testRangeVarSelectClosure`'s spec (a goose semantics test, `loopvars.go`).
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

abbrev github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testRangeVarSelectClosure.spec : Prop :=
  TestFunOk (GF := GF) testRangeVarSelectClosure

end spec

end Perennial
