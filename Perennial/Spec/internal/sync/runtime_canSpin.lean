/-
`internal/sync.runtime_canSpin`'s spec.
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

abbrev internal.sync.runtime_canSpin.spec : Prop :=
  ∀ (i : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.sync }}
      (App (Val (@! internal.sync.runtime_canSpin)) (Val #i))
    {{ (b : Bool), RET #b; True }}

end spec

end Perennial
