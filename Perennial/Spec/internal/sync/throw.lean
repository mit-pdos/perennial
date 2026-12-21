/-
`internal/sync.throw`'s spec.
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

/-- `throw` does not return: the process ends. -/
abbrev internal.sync.throw.spec : Prop :=
  ∀ (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.sync }}
      (App (Val (@! internal.sync.throw)) (Val #s))
    {{ RET #(); False }}

end spec

end Perennial
