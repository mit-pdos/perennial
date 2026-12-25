/-
`log.Logger.SetOutput`'s spec.
-/
module

public import Perennial.Proof.log.Base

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
variable [package_sem : log.Assumptions]

/-- `l.SetOutput(w)` sets the logger's output (under `outMu`) and records whether it is
`io.Discard` (`log.isDiscardWriter`); it does not fail, whatever `w` is. -/
abbrev log.Logger.SetOutput.spec : Prop :=
  ∀ (l : Loc) (w : GoInterface),
    {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ log.ownLogger l }}
      (App (Val (l @!! go.GoType.PointerType log.Logger.ty @!! go!"SetOutput")) (Val #w))
    {{ RET #(); log.ownLoggerDiscard l (log.isDiscardWriter w) }}

end spec

end Perennial
