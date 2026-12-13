/-
`crypto.internal.sysrand.Read`'s spec.
-/
module

public import Perennial.Proof.crypto.internal.sysrand.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : crypto.internal.sysrand.Assumptions]

/-- `Read(b)` (the Go model, `goose/model/overlay/crypto/internal/sysrand`) fills `b`, or ends the process. -/
abbrev crypto.internal.sysrand.Read.spec : Prop :=
  ∀ (b : GoSlice) (xs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.crypto.internal.sysrand ∗ b ↦* xs }}
      (App (Val (@! Read)) (Val #b))
    {{ RET #(); ∃ ys : List w8, ⌜ys.length = xs.length⌝ ∗ b ↦* ys }}

end spec

end Perennial
