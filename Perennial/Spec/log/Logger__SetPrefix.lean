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

/-- `l.SetPrefix(prefix)` sets the logger's prefix. -/
abbrev log.Logger.SetPrefix.spec : Prop :=
  ∀ (l : Loc) (pfx : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ log.ownLogger l }}
      (App (Val (l @!! go.GoType.PointerType log.Logger.ty @!! go!"SetPrefix")) (Val #pfx))
    {{ RET #(); log.ownLogger l }}

end spec

end Perennial
