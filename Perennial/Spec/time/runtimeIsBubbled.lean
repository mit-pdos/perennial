/-
`time.runtimeIsBubbled`'s spec.
-/
module

public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `runtimeIsBubbled()` (true only inside a `testing/synctest` bubble, which the model has none
of; its Go model returns `false`): `false`. -/
abbrev time.runtimeIsBubbled.spec : Prop :=
    {{ (True : IProp GF) }}
      (App (Val (@! time.runtimeIsBubbled)) (Val #()))
    {{ RET #false; True }}

end spec

end Perennial
