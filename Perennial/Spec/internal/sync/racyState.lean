/-
`internal/sync.racyState`'s spec.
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

/-- `racyState(m)` is an arbitrary `int32` (the reference implementation's racy read). -/
abbrev internal.sync.racyState.spec : Prop :=
  ∀ (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.sync ∗ isLock γ m R }}
      (App (Val (@! internal.sync.racyState)) (Val #m))
    {{ (v : w32), RET #v; True }}

end spec

end Perennial
