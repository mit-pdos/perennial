/-
`internal/sync.(*Mutex).lockSlow`'s spec.
-/
module

public import Perennial.Proof.internal.sync.Base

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
variable [package_sem : internal.sync.Assumptions]

/-- `lockSlow` is `Lock` without its fast path. -/
abbrev internal.sync.Mutex.lockSlow.spec : Prop :=
  ∀ (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.sync ∗ isLock γ m R }}
      (App (Val (m @!! go.GoType.PointerType Mutex.ty @!! go!"lockSlow")) (Val #()))
    {{ RET #(); ownLock γ m ∗ R }}

end spec

end Perennial
