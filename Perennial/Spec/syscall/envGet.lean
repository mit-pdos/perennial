/-
`syscall.envGet`'s spec.
-/
module

public import Perennial.Proof.syscall.Base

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
variable [package_sem : syscall.Assumptions]

/-- `envGet(key)`, the primitive stub of `Getenv's Go model (`TrustedCode/syscall.lean`): the value
of `key` in the environment the process was launched with (`goEnv key`, the machine's
`state.env key`). -/
abbrev syscall.envGet.spec : Prop :=
  ∀ (key : GoString),
    {{ (True : IProp GF) }}
      (App (Val (@! envGet)) (Val #key))
    {{ RET #(goEnv (GF := GF) key); True }}

end spec

end Perennial
