/-
`context.initialize'`'s spec.
-/
module

public import Perennial.Proof.context.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `context`'s package initialization (`wp_initialize'`).

The initializer allocates the package's variables, initializes `errors`,
`internal/reflectlite`, `sync`, `sync/atomic` and `time`, sets `Canceled = errors.New("context canceled")`,
`DeadlineExceeded = deadlineExceededError{}` and `closedchan = make(chan struct{})`, and runs
`init()`, which closes `closedchan`. It establishes `isInit` (the `goroutines` counter in an
invariant, the fixed `closedchan` and `Canceled`, whose dynamic types `*errors.errorString` and
`deadlineExceededError` are in the type set of `error`: `isTypedErr`, from their method sets,
`errorString_is_error` and `deadlineExceededError_is_error`; `Canceled`'s `s` field, which holds
`"context canceled"`, and `DeadlineExceeded`'s value `deadlineExceededError{}`, from which
`isCtxErr_of_Canceled` and `isCtxErr_of_DeadlineExceeded` make the errors of `Err()`'s
contract). -/
abbrev context.initialize'.spec : Prop :=
  ∀ (get_is_pkg_init : GoString → IProp GF),
    GetIsPkgInitProp pkg_id.context get_is_pkg_init →
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.context }}

end spec

end Perennial
