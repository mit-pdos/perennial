/-
`internal.testlog.Logger`'s spec.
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

/-- `Logger()` returns nil: no test logger is set under the package's fact. -/
abbrev internal.testlog.Logger.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
    (App (Val (@! Logger)) (Val #()))
  {{ RET #interface.nil; True }}

end spec

end Perennial
