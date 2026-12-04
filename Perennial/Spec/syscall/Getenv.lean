/-
`syscall.Getenv`'s spec.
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

/-- `Getenv(key)` (its Go model) returns the value of `key` in the environment the process was
launched with (`goEnv key`), and `found`, which is true when the value is non-empty. -/
abbrev syscall.Getenv.spec : Prop :=
  ∀ (key : GoString),
    {{ (True : IProp GF) }}
      (App (Val (@! Getenv)) (Val #key))
    {{ (found : Bool), RET (PairV #(goEnv (GF := GF) key) #found);
        ⌜goEnv (GF := GF) key ≠ go!"" → found = true⌝ }}

end spec

end Perennial
