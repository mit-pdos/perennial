/-
`log.Logger.SetPrefix`'s spec.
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

/-- `l.SetPrefix(prefix)` sets the logger's prefix. Whether it discards, `d`, is kept. -/
abbrev log.Logger.SetPrefix.spec : Prop :=
  ∀ (l : Loc) (d : Bool) (pfx : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ log.ownLoggerDiscard l d }}
      (App (Val (l @!! go.GoType.PointerType log.Logger.ty @!! go!"SetPrefix")) (Val #pfx))
    {{ RET #(); log.ownLoggerDiscard l d }}

end spec

end Perennial
