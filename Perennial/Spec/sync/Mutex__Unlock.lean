/-
`sync.(*Mutex).Unlock`'s spec.
-/
module

public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

/-- This form is useful for defer statements. -/
abbrev sync.Mutex.Unlock.spec : Prop :=
  ∀ (γ : internal.sync.LockNames) (m : Loc) (R : IProp GF),
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ isMutex γ m R ∗ ownMutex γ m ∗ ▷ R }}
      (App (Val (m @!! go.GoType.PointerType Mutex.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); True }}

end spec

end Perennial
