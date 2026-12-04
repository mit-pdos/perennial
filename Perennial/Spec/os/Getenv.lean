/-
`os.Getenv`'s spec.
-/
module

public import Perennial.Proof.internal.testlog.Base
public import Perennial.Proof.syscall.Base
public import Perennial.GeneratedProof.os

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
variable [package_sem : os.Assumptions]

/-- `Getenv(key)` returns the value of `key` in the environment the process was launched with
(`goEnv key`, the machine's `state.env key`); `internal/testlog`'s logger is nil (its `isPkgInit`),
so it reports the key to no test logger. -/
abbrev os.Getenv.spec : Prop :=
  ∀ (key : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.testlog }}
      (App (Val (@! Getenv)) (Val #key))
    {{ RET #(goEnv (GF := GF) key); True }}

end spec

end Perennial
