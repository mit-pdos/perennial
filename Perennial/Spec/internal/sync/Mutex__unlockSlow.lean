/-
`internal/sync.(*Mutex).unlockSlow`'s spec.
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

/-- `unlockSlow new` after `Unlock`'s `AddInt32` returned `new` (so `new` has no
`mutexLocked`): if `new` has `mutexStarving`, the unlocker hands the lock off (`ownHandoff`, the
invariant `R` and the transit flag); otherwise it has given the lock back already. -/
abbrev internal.sync.Mutex.unlockSlow.spec : Prop :=
  ∀ (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF) (new : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.sync ∗ isLock γ m R ∗
        ⌜internal.sync.bL new = false⌝ ∗
        (if internal.sync.bS new then internal.sync.ownHandoff γ R else True) }}
      (App (Val (m @!! go.GoType.PointerType Mutex.ty @!! go!"unlockSlow")) (Val #new))
    {{ RET #(); True }}

end spec

end Perennial
