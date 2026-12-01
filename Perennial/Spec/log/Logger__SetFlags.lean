/-
`log.Logger.SetFlags`'s spec.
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

/-- `l.SetFlags(flag)` sets the logger's flags. -/
abbrev log.Logger.SetFlags.spec : Prop :=
  ∀ (l : Loc) (flag : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ log.ownLogger l }}
      (App (Val (l @!! go.GoType.PointerType log.Logger.ty @!! go!"SetFlags")) (Val #flag))
    {{ RET #(); log.ownLogger l }}

end spec

end Perennial
