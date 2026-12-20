/-
`internal/sync.runtime_SemacquireMutex`'s spec.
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

/-- The model of `runtime_SemacquireMutex`: it returns once it has decremented a positive count,
the linearization point. -/
abbrev internal.sync.runtime_SemacquireMutex.spec : Prop :=
  ∀ (s : Loc) (γs : GName) (lifo : Bool) (skip : w64),
    ⊢ ∀ Φ : val → IProp GF,
      iprop(isPkgInit (PROP := IProp GF) pkg_id.internal.sync ∗
        inv internal.sync.semaN (internal.sync.semaInv s γs)) -∗
      (|={⊤ \ ↑internal.sync.semaN,∅}=> ▷ ∃ c : w32, ghostVar γs (1 : Qp).half c ∗
        (⌜uint.nat c > 0⌝ → ghostVar γs (1 : Qp).half (c - W32 1) ={∅,⊤ \ ↑internal.sync.semaN}=∗
          Φ #())) -∗
      WP (App (App (App (Val (@! internal.sync.runtime_SemacquireMutex)) (Val #s)) (Val #lifo))
        (Val #skip)) {{ Φ }}

end spec

end Perennial
