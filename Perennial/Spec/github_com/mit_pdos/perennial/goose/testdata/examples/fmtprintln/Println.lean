/-
`github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Println`'s spec.
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Assumptions]

/-- `Println()` does not panic: `fmt.Fprintln(r, "a", 12, "b c")` writes exactly `a 12 b c` and a
newline. -/
abbrev github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Println.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln }}
    (App (Val (@! Println)) (Val #()))
  {{ RET #(go!"a 12 b c\n"); True }}

end spec

end Perennial
