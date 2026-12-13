/-
`github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Fill`'s spec.
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Assumptions]

/-- `Fill()` (`io.ReadFull(rand.Reader, b)` of a 16-byte `b`) does not panic: it returns 16
bytes. -/
abbrev github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Fill.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand }}
    (App (Val (@! Fill)) (Val #()))
  {{ (b : GoSlice), RET #b; ∃ ys : List w8, ⌜ys.length = 16⌝ ∗ b ↦* ys }}

end spec

end Perennial
