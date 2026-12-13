/-
`internal.testlog.Getenv`'s spec.
-/
module

public import Perennial.Proof.internal.testlog.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.testlog.Assumptions]

/-- `Getenv(name)` does nothing: no test logger is set under the package's fact. -/
abbrev internal.testlog.Getenv.spec : Prop :=
  ∀ (name : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
      (App (Val (@! Getenv)) (Val #name))
    {{ RET #(); True }}

end spec

end Perennial
