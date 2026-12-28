/-
Shared definitions of the proofs of the Go `context` package: its `isPkgInit` (`isInit`),
the ghost names and descriptor of a context (`ContextNames`, `ContextDesc`), the predicates
(`isContext`, `isContextDone`, `ContextClosed`, `isCancelCtxOf`, the `*cancelCtx` invariants,
`childCancelSpec`, `cancelSpec`, ...), the method-set facts of the initializer
(`errorString_is_error`, `deadlineExceededError_is_error`), and lemmas about them.

The design of the specs of Go's `context` package (the triples of its functions are in
`Perennial/Spec/context/`, one per function; the names below that are not the Link's are in
`Results.lean`).

Proved: `wp_Background`; `wp_WithCancel_Background` (`WithCancel(Background())`),
`wp_WithCancel` for a parent that is itself a `*cancelCtx` made by `WithCancel`
(`isCancelCtxCtx`), `wp_WithCancel_ctx` for any parent (`isContext`; the new context's Done
proposition is the parent's `∨ PDone'`, `PDone'` what its cancel function needs) and its corollary
`wp_WithCancel_any` (Done proposition `True`); the `*cancelCtx` methods (`wp_cancelCtx_Done`, `wp_cancelCtx_Err`,
`wp_cancelCtx_Value`, `wp_cancelCtx_cancel`); `Value` at the other keys (`CtxValue.lean`:
`ctxValue`, and `ctxValueFrom` in the constructors' posts); `propagateCancel` (`wp_propagateCancel_background`,
`wp_propagateCancel_cancelCtx`, and `wp_propagateCancel_ctx` for any `isContext` parent and a
child whose `cancel` needs the parent's Done proposition, `wp_propagateCancel_any` one whose
`cancel` needs nothing); `wp_withCancel`, `wp_WithCancel_gen`,
`wp_removeChild`; `wp_parentCancelCtx` (any context), `wp_parentCancelCtx_background`,
`wp_parentCancelCtx_self`, `wp_parentCancelCtx_timer`; `wp_Cause`; the `*timerCtx` methods
(`wp_timerCtx_cancel`, `wp_timerCtx_Done`, ...) and `isContext_timerCtx`;
`wp_WithDeadlineCause`, and from it `wp_WithDeadline` and `wp_WithTimeout`.

Not proved: `propagateCancel`'s branches for a parent that `parentCancelCtx` does not resolve to a
`*cancelCtx` (a parent with an `AfterFunc` method, `parent.(afterFuncer)`, and the goroutine for
any other parent). They need the method set of the parent's dynamic type (for the type assertion
to `afterFuncer`, decided by `go_type_set` when it is known) and a spec of its `AfterFunc`. The
proofs show they are not taken: `Background()`'s `Done()` is `nil`, and every `isContext` is
resolved by `parentCancelCtx` (`"#HParentCC"`, true of the `*cancelCtx` and `*timerCtx` contexts
made here).

Design (see also the comments at each definition):
* Lazily determined Done channel. A context's Done channel cannot be fixed when the context
  is created: `cancelCtx.Done` makes the channel lazily at the first `Done()` call, or
  `cancel` stores the shared, already closed `closedchan` if it runs first. So a spec of
  `WithCancel` etc. that fixes the new context's channel at return time would be false.
  Instead:
  - `ContextDesc` has `Done_gn : ContextNames`, two ghost names: `doneGn`, a one-shot cell
    holding the Done channel once it is determined, and `closedGn`, the "context is done"
    flag.
  - `ContextClosed γ` (persistent): the context is done.
  - `isContextDone s ch γch` (persistent): `ch` is the Done channel; the done cell holds `ch`,
    and either `ch` is a broadcast channel with an existential proposition `Q` implying
    `□ s.PDone ∗ ContextClosed s.Done_gn`, or `ch` is closed (an invariant holds its state
    `Closed []`: `closedchan`) and the context is done. Client lemmas: `isContextDone_is_chan`,
    `isContextDone_receive` (`recvAu`, e.g. for a `select` case),
    `isContextDone_nonblocking_receive`, `isContextDone_agree` (successive `Done()` calls
    return the same channel), `isContextDone_weaken`.
  - `isContext`: `"#HDone"` returns some `ch` with `isContextDone s ch γch`; `"#HErr"` takes
    `ContextClosed s.Done_gn` for `cl = Done` (nothing otherwise) and returns
    `□ s.PDone ∗ ContextClosed s.Done_gn` for a non-nil error, which is `Canceled`'s or
    `DeadlineExceeded`'s value (`isCtxErr`: Go's contract of `Context.Err`).
  - `isContext_weaken`: `isContext` is monotone in `PDone`.
  - `wp_WithCancel`, `wp_WithDeadlineCause`, `wp_WithDeadline`, `wp_WithTimeout` return
    fresh ghost names `γ' : ContextNames` for the new context (`Done_gn := γ'`).
* A `*cancelCtx` `c` with ghost names `γ` and Done proposition `P` (`isCancelCtxOf c γ P`,
  persistent):
  - `cancelCtxInv` (an invariant): the `atomic.Value` cells `done` and `err` (the trusted model
    of `sync/atomic.Value`, `sync.atomic.ownValue`), which the Go code also reads without the
    lock, with half of the ghost cells `γ.doneGn` / `γ.closedGn` while they are unset. Once the
    Done channel is set, `isContextDone` and `doneFresh` (it is not `closedchan`, or the context
    is done; a channel made by `Done()` is fresh by `chan.wp_make1_ne`); once `err` is set, it is
    a typed error (`isTypedErr`) that is `Canceled`'s or `DeadlineExceeded`'s value
    (`isCtxErr`), `□ P` and `ContextClosed γ`.
    The invariant has a further index, the errors `A : GoInterface → Prop` that `err` may take,
    fixed when the context is made (`withCancel`'s `A`): `fun _ => True` for every context but a
    `WithCancel(Background())` child made by `wp_WithCancel_Background_canceled`, whose `A` is
    `(· = Canceled's value)` (only its own cancel function cancels it), so that its `Err()` returns
    `Canceled`'s value once it is cancelled (`errIsCanceled`). `isCancelCtxOfA c γ P A` carries
    it; `c.cancel(rm, err, cause)` needs `isCancelCtxOfA c γ P A` and `A err`, and `c.Err()`
    returns an error `A` allows. `isCancelCtxOf c γ P` (`∃ A`) is what the other methods,
    `Value(&cancelCtxKey)` and `parentCancelCtx` need or find: it gives no right to cancel `c`
    (a cancellation of `c` gets its `isCancelCtxOfA` when `c` is made: its cancel function,
    the `childCancelSpec` its parent stores, a `*timerCtx`'s `cancel`).
  - `cancelCtxLockInv` (lock invariant of `c.mu`): `children`, `cause`, the other halves of the
    ghost cells, the right to close a Done channel made by `Done()`
    (`ownBroadcastChan .. .Pending`), and, until `c` is canceled, the children (`childrenInv`).
  - `childrenInv`: the `children` map (`map[canceler]struct{}`, keyed by interface values) with,
    for each key `k`, the stored spec `childCancelSpec P k` of `k.cancel(false, err, cause)`
    given `□ P`. The specs are stored in the lock invariant (impredicatively), so no induction
    over the depth of the context tree is needed: `wp_cancelCtx_cancel` uses the stored specs of
    `c`'s children, and `wp_propagateCancel_cancelCtx` stores `childCancelSpec_cancelCtx` for a
    new child.
  - `isCancelCtx c` (`∃ γ P, isCancelCtxOf c γ P`) is what `Value(&cancelCtxKey)` returns
    (`isCancelCtxAny`, in `isContext`'s `"#HValue"`); `isCancelCtxCtx ctx s` says that `ctx` is
    a `*cancelCtx` with the names and Done proposition of `s` (what `wp_WithCancel` needs of its
    parent).
* Cancel functions: `□ PDone' -∗ ▷ (ContextClosed γ' -∗ Φ #())` (`cancelSpec`): closing a
  broadcast channel needs the persistent `□ PDone`, and the call makes the context done.
  Propagation: a context made by `WithCancel(parent)` with a `*cancelCtx` parent is in the
  parent's `children` (or canceled at once if the parent is already done); the parent's `cancel`
  cancels each child before it returns (under the parent's lock). The child's Done proposition
  is `parent.PDone ∨ PDone'`.
* `isInit`: `"#Hclosedchan"`: the global `closedchan` holds a
  fixed channel; `"#HCanceled"`: the global `Canceled` holds a fixed typed error. Go never writes
  either after initialization. `parentCancelCtx` compares `parent.Done()` with `closedchan`.
  `"#HCanceledCell"`/`"#HDeadlineExceededTy"`: what the two errors are (`Canceled`'s
  `*errorString` with its message, `DeadlineExceeded`'s dynamic type), which `isCtxErr_cases`
  gives a client of `Err()`.
* `isClosedchanInit` (persistent; ghost state): `closedchan`'s channel is closed (an
  invariant holds its state `Closed []`; `init` closes it), which `cancel` (it stores
  `closedchan`) and `Done` need. A conjunct of `isInit` (`isClosedchanInit_of_init`). Every `*cancelCtx`
  carries it (`isCancelCtxOf`); `wp_WithCancel_Background` (and `wp_withCancel`,
  `wp_WithCancel_gen`) take it as a premise; `wp_WithCancel` gets it from its parent.
* `isTypedErr e`: `e` is a non-nil error whose dynamic type is in `error`'s type set (so
  `e.(error)`, in `cancelCtx.Err`, succeeds). True of every Go error; tracked since the model has
  no method-set facts (`Canceled`'s and `DeadlineExceeded`'s are assumed in `isInit`).
* `isContext` includes `"#HValue"`, the spec of `c.Value(&cancelCtxKey)`: the result, if it
  is a `*cancelCtx`, is a valid one (`isCancelCtx`). `Cause`, `parentCancelCtx` (and through
  it `removeChild`) call `Value(&cancelCtxKey)` to find the innermost `*cancelCtx`.
* `isContext` includes `"#HInner"`, the innermost `*cancelCtx` in the chain form
  (`innerCancelCtx`, over `ctxValue`, whose definitions are here; their laws are in
  `CtxValue.lean`): what `context.value(c, &cancelCtxKey)` returns, which a `*valueCtx` child runs
  in place of `c.Value`, so that a `*valueCtx` over any context is one (`isContext_valueCtx`).
* `wp_WithDeadlineCause`, `wp_WithDeadline`: the deadline is an existential `some d'` with
  `d' = d ∨ parent_desc.Deadline = some d'`, since when the parent's deadline is earlier,
  `WithDeadlineCause` returns `WithCancel(parent)`.
* `isContext` also says (`"#HErrDone"`, `"#HDoneFresh"`, `"#HParentCC"`, `"#HClosedchan"`) what a
  child's `propagateCancel` needs of its parent: once done, `Err()` returns a typed error; the
  Done channel is not `closedchan` unless the context is done; `parentCancelCtx` finds a
  `*cancelCtx` whose Done proposition gives the context's (so the branches above are not reached,
  and a child it cancels learns why); and `context`'s `isClosedchanInit`.
* A `*cancelCtx`'s lock invariant has an extra resource `R` (`cancelCtxLockInv`,
  `isCancelCtxOfR`; `isCancelCtxOf` hides it): the fields of an enclosing struct that the same
  `mu` protects, a `*timerCtx`'s `timer` (`timerR`: `nil` or a timer from `AfterFunc`,
  `time.isFuncTimer`). `timerCtx.cancel` stops it (`time.Timer.wp_Stop_func`).
* A `*timerCtx` (the context of `WithDeadlineCause`) has Done proposition `True`: its cancel
  function, its `AfterFunc` callback and its parent's cancellation all cancel it with nothing
  to give. `time.AfterFunc` runs the callback in a goroutine (`time.wp_AfterFunc`; the runtime's
  timer is a Go model, `goose/model/overlay/time`).

Notes:
* Texan triples nested inside `isContext` are written out as
  `□ ∀ Φ, P -∗ ▷ (∀ x, Q -∗ Φ v) -∗ WP e {{ Φ }}`.
* The broadcast idiom fixes `hlc := HasLC.hasLC` and uses `[allG GF]`; the package-init
  instances are generic in `hlc`.
* A context whose Done channel is `nil` (never canceled, e.g. `Background()`) does not
  satisfy `isContext`: `isContextDone` includes `isChan`, which excludes `nil`.
-/
module

public import Perennial.Proof.ProofPrelude
public import Perennial.Code.context
public import Perennial.GeneratedProof.context
public import Perennial.Proof.sync.atomic.Base
public import Perennial.Proof.sync.Base
public import Perennial.Proof.time.Base
public import Perennial.Proof.errors.Base
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Proof.CallerSupplied

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace context

/-- Ghost names of a context (see the file header). -/
structure ContextNames where
  mk ::
  /-- `dghostVar (Option GoChan)`: the context's Done channel, fixed (as `some ch`, then
  discarded) by whoever determines it, e.g. the first `Done()` or `cancel` of a `*cancelCtx`. -/
  doneGn : GName
  /-- `dghostVar Bool`: `true` (discarded) once the context is done. -/
  closedGn : GName

/-! Context logical descriptor. -/
/-- The Done channel is not part of the descriptor: `Done_gn : ContextNames` holds the ghost
names through which the Done channel is determined later (see the file header). -/
structure ContextDesc [GooseExts] (PROP : Type) where
  mk ::
  Values : GMap GoInterface GoInterface
  Deadline : Option time.Time
  Done_gn : ContextNames
  PDone : PROP

/-- The errors a `*cancelCtx` may store: `err e` for its `err` field, `cause e` for its `cause` field
(persistent). A `*cancelCtx` stores its own cancellations' errors and its parent's (`propagateCancel`,
`cancel`), and a parent of another type may return an error of its own from `Err()`; so the error set
of a context is a parameter. -/
structure CtxErrs [GooseExts] (GF : BundledGFunctors) where
  mk ::
  err : GoInterface → IProp GF
  cause : GoInterface → IProp GF
  err_persistent : ∀ e, Persistent (err e)
  cause_persistent : ∀ e, Persistent (cause e)

attribute [instance] CtxErrs.err_persistent CtxErrs.cause_persistent

/-- The cause `c.cancel(_, err, cause)` stores: `cause`, or `err` if it is `nil`. -/
def causeOf [GooseExts] (err cause : GoInterface) : GoInterface :=
  match cause with
  | .nil => err
  | .ok _ => cause

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- Namespace of the invariant saying that `closedchan` is closed. -/
def closedchanN : Namespace := nroot .@ "context.closedchan"

/-- `e` is a non-nil error whose dynamic type is in the type set of `error` (so the type
assertion `e.(error)` succeeds). Every error value has this property in Go; in the model it is a
fact about the error's dynamic type (`go_type_set` proves it from the type's method set), so it
is tracked explicitly. -/
def isTypedErr [GoLocalContext] [GoSemanticsFunctions] (e : GoInterface) : Prop :=
  match e with
  | .ok ii => go.typeSetContains ii.ty go.error = true
  | .nil => False

theorem isTypedErr_ne_nil [GoLocalContext] [GoSemanticsFunctions] {e : GoInterface} (h : isTypedErr e) : e ≠ interface.nil := by
  cases e <;> simp_all [isTypedErr]

/-- `context`'s package-init fact about `closedchan`: the global `closedchan` holds a fixed
channel, which is closed (`init` closes it; Go never writes `closedchan` afterwards): an
invariant holds its channel state `Closed []`. Persistent. Part of `isInit` (`"#Hcci"`;
`isClosedchanInit_of_init`), so any program that has initialized `context` has it. Every
`*cancelCtx` also carries it (`isCancelCtxOf`'s `"#Hcci"`), so only creating one from scratch
(`wp_withCancel`, `wp_WithCancel_gen`, `wp_WithCancel_Background`) takes it as a premise. -/
def isClosedchanInit : IProp GF :=
  iprop(∃ (ch : GoChan) (γ : ChanNames), globalAddr context.closedchan ↦□ ch ∗
    isChan ch γ Unit ∗ inv closedchanN (ownChan γ Unit (.Closed [])))

instance isClosedchanInit_pers : Persistent (isClosedchanInit (GF := GF)) := by
  unfold isClosedchanInit; infer_instance

/-- `e` is the value of `Canceled` or of `DeadlineExceeded`: the errors a done context's `Err()`
may return. Go's contract of `Context.Err`: "If Done is closed, Err returns a non-nil error
explaining why: DeadlineExceeded if the context's deadline passed, or Canceled if the context was
canceled for some other reason." (A `*cancelCtx` stores `Canceled`, `DeadlineExceeded` or its
parent's `Err()`.) With what the two values are, which `context`'s initializer fixes (`isInit`'s
`"#HCanceledCell"` and `"#HDeadlineExceededTy"`): `Canceled`'s is `errors.New("context
canceled")`, a `*errors.errorString` whose `s` field holds the message for good;
`DeadlineExceeded`'s is `deadlineExceededError{}` (no `*errorString`). Persistent; made by
`isCtxErr_of_Canceled` and `isCtxErr_of_DeadlineExceeded`, from `isPkgInit`. -/
def isCtxErr (e : GoInterface) : IProp GF :=
  iprop((globalAddr context.Canceled ↦□ e ∗ ∃ x : Loc,
      ⌜e = interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x⌝ ∗
      x.[errors.errorString, go!"s"] ↦□ go!"context canceled") ∨
    (globalAddr context.DeadlineExceeded ↦□ e ∗
      ⌜e = interface.mkOk context.deadlineExceededError.ty #(zero_val context.deadlineExceededError)⌝))

instance isCtxErr_pers (e : GoInterface) : Persistent (isCtxErr (GF := GF) e) := by
  unfold isCtxErr; infer_instance

/-- The errors `Canceled` and `DeadlineExceeded` (those `A` allows), with nothing said of the causes:
the error set of `isContext`. -/
def CtxErrs.std (A : GoInterface → Prop) : CtxErrs GF where
  err e := iprop(isCtxErr e ∗ ⌜A e⌝)
  cause _ := iprop(True)
  err_persistent _ := inferInstance
  cause_persistent _ := inferInstance

theorem CtxErrs.std_err (A : GoInterface → Prop) (e : GoInterface) :
    (CtxErrs.std (GF := GF) A).err e = iprop(isCtxErr e ∗ ⌜A e⌝) := rfl

theorem CtxErrs.std_cause (A : GoInterface → Prop) (e : GoInterface) :
    (CtxErrs.std (GF := GF) A).cause e = iprop(True) := rfl

/-- The errors and causes of `X` are among `Y`'s (persistent). -/
def CtxErrs.sub (X Y : CtxErrs GF) : IProp GF :=
  iprop(□ (∀ e : GoInterface, X.err e -∗ Y.err e) ∗ □ (∀ e : GoInterface, X.cause e -∗ Y.cause e))

instance CtxErrs.sub_persistent (X Y : CtxErrs GF) : Persistent (CtxErrs.sub X Y) := by
  unfold CtxErrs.sub; infer_instance

theorem CtxErrs.sub_err (X Y : CtxErrs GF) (e : GoInterface) :
    ⊢ CtxErrs.sub X Y -∗ X.err e -∗ Y.err e := by
  unfold CtxErrs.sub
  iintro ⟨#H, -⟩ He
  iapply H $$ He

theorem CtxErrs.sub_cause (X Y : CtxErrs GF) (e : GoInterface) :
    ⊢ CtxErrs.sub X Y -∗ X.cause e -∗ Y.cause e := by
  unfold CtxErrs.sub
  iintro ⟨-, #H⟩ He
  iapply H $$ He

theorem CtxErrs.sub_std (X : CtxErrs GF) (A : GoInterface → Prop) (e : GoInterface) :
    ⊢ CtxErrs.sub X (CtxErrs.std A) -∗ X.err e -∗ isCtxErr e ∗ ⌜A e⌝ :=
  CtxErrs.sub_err X (CtxErrs.std A) e

theorem CtxErrs.sub_refl (X : CtxErrs GF) : ⊢ CtxErrs.sub X X := by
  unfold CtxErrs.sub
  isplitl []
  · imodintro; iintro %e H; iexact H
  · imodintro; iintro %e H; iexact H

theorem CtxErrs.sub_trans (X Y Z : CtxErrs GF) :
    ⊢ CtxErrs.sub X Y -∗ CtxErrs.sub Y Z -∗ CtxErrs.sub X Z := by
  unfold CtxErrs.sub
  iintro ⟨#H1, #H2⟩ ⟨#H3, #H4⟩
  isplitl []
  · imodintro; iintro %e H; iapply H3; iapply H1 $$ H
  · imodintro; iintro %e H; iapply H4; iapply H2 $$ H

theorem CtxErrs.std_sub (A : GoInterface → Prop) :
    ⊢ CtxErrs.sub (CtxErrs.std (GF := GF) A) (CtxErrs.std (fun _ => True)) := by
  unfold CtxErrs.sub
  simp only [CtxErrs.std_err, CtxErrs.std_cause]
  isplitl []
  · imodintro
    iintro %e ⟨#H, -⟩
    isplitl []
    · iexact H
    · ipureintro; trivial
  · imodintro; iintro %e -; itrivial

/-- `Y` has what a cancel function stores: `Canceled`'s value, as the error and as the cause
(persistent). -/
def CtxErrs.hasCanceled (Y : CtxErrs GF) : IProp GF :=
  iprop(□ ∀ e : GoInterface, globalAddr context.Canceled ↦□ e -∗ Y.err e ∗ Y.cause e)

instance CtxErrs.hasCanceled_persistent (Y : CtxErrs GF) : Persistent (CtxErrs.hasCanceled Y) := by
  unfold CtxErrs.hasCanceled; infer_instance

/-- `Y` has what a timer made with the cause `cause` stores: `DeadlineExceeded`'s value, and `cause`
or, if it is `nil`, that value (persistent). -/
def CtxErrs.hasDeadline (Y : CtxErrs GF) (cause : GoInterface) : IProp GF :=
  iprop(□ ∀ e : GoInterface, globalAddr context.DeadlineExceeded ↦□ e -∗
    Y.err e ∗ Y.cause (causeOf e cause))

instance CtxErrs.hasDeadline_persistent (Y : CtxErrs GF) (cause : GoInterface) :
    Persistent (CtxErrs.hasDeadline Y cause) := by
  unfold CtxErrs.hasDeadline; infer_instance

/-- The package invariant:
* `"Hgoroutines"`: the `goroutines` counter;
* `"#Hclosedchan"`: the global `closedchan` holds a fixed channel;
* `"#HCanceled"`: the global `Canceled` holds a fixed error (`errors.New("context
  canceled")`), whose type implements `error` (`isTypedErr`);
* `"#HDeadlineExceeded"`: likewise for `DeadlineExceeded` (`deadlineExceededError{}`);
* `"#Hcci"`: `closedchan`'s channel is closed (`isClosedchanInit`, ghost state: the channel's
  names and an invariant on its state). Appended last, so patterns ending in a catch-all
  that destructure the earlier conjuncts are unaffected.
* `"#HCanceledCell"`: `Canceled`'s value is a `*errors.errorString` whose `s` field holds
  `"context canceled"` for good (`errors.New` writes it once);
* `"#HDeadlineExceededTy"`: `DeadlineExceeded`'s value is `deadlineExceededError{}` (so it is no
  `*errors.errorString`). These two are also appended after `"#Hcci"`.
Go never writes `closedchan`, `Canceled` or `DeadlineExceeded` after initialization. -/
abbrev isInit : IProp GF :=
  iprop("Hgoroutines" ∷
    inv nroot (∃ g, sync.atomic.ownInt32 (globalAddr context.goroutines) (DFrac.own 1) g) ∗
  "#Hclosedchan" ∷ (∃ ch : GoChan, globalAddr context.closedchan ↦□ ch) ∗
  "#HCanceled" ∷ (∃ e : GoInterface, globalAddr context.Canceled ↦□ e ∗ ⌜isTypedErr e⌝) ∗
  "#HDeadlineExceeded" ∷
    (∃ e : GoInterface, globalAddr context.DeadlineExceeded ↦□ e ∗ ⌜isTypedErr e⌝) ∗
  "#Hcci" ∷ isClosedchanInit ∗
  "#HCanceledCell" ∷ (∃ x : Loc, globalAddr context.Canceled ↦□
      interface.mkOk (go.GoType.PointerType errors.errorString.ty) #x ∗
    x.[errors.errorString, go!"s"] ↦□ go!"context canceled") ∗
  "#HDeadlineExceededTy" ∷ globalAddr context.DeadlineExceeded ↦□
      interface.mkOk context.deadlineExceededError.ty #(zero_val context.deadlineExceededError) ∗
  "_" ∷ True)

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.context :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.context :=
  build_get_is_pkg_init_wf

end init

section is_error
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `*errors.errorString` is in the type set of `error` (it has the method `Error() string`,
with a pointer receiver): from the method sets of `errors.Assumptions`. -/
theorem errorString_is_error :
    go.typeSetContains (go.GoType.PointerType errors.errorString.ty) go.error = true := by
  go_type_set

/-- `context.deadlineExceededError` is in the type set of `error` (it has the method
`Error() string`, with a value receiver). -/
theorem deadlineExceededError_is_error :
    go.typeSetContains context.deadlineExceededError.ty go.error = true := by
  go_type_set

/-- `deadlineExceededError` is not a pointer type (so `DeadlineExceeded`'s value is no
`*errors.errorString`). -/
theorem deadlineExceededError_ne_ptr (t : go.GoType) :
    context.deadlineExceededError.ty ≠ go.GoType.PointerType t := by
  unfold context.deadlineExceededError.ty; intro h; cases h

end is_error

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

theorem isInit_access :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ isInit (GF := GF) := by
  with_unfolding_all exact isPkgInit_access (PROP := IProp GF) pkg_id.context

/-- `closedchan` is closed once `context` is initialized. -/
theorem isClosedchanInit_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ isClosedchanInit (GF := GF) := by
  iintro #Hpkg
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, #Hcci, -⟩
  iexact Hcci

/-- `Canceled`'s value is a context's error (`isCtxErr`), once `context` is initialized. -/
theorem isCtxErr_of_Canceled (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ globalAddr context.Canceled ↦□ e -∗
      isCtxErr e := by
  iintro #Hpkg #He
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, ⟨%x, #Hcx, #Hs⟩, -, -⟩
  icombine He Hcx gives %h
  unfold isCtxErr
  ileft
  iframe He
  iexists x
  iframe Hs
  ipureintro; exact h

/-- `DeadlineExceeded`'s value is a context's error (`isCtxErr`), once `context` is
initialized. -/
theorem isCtxErr_of_DeadlineExceeded (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ globalAddr context.DeadlineExceeded ↦□ e -∗
      isCtxErr e := by
  iintro #Hpkg #He
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨-, -, -, -, -, -, #Hdv, -⟩
  icombine He Hdv gives %h
  unfold isCtxErr
  iright
  iframe He
  ipureintro; exact h

/-- A context's error is a typed error. -/
theorem isCtxErr_typed (e : GoInterface) : isCtxErr (GF := GF) e ⊢ ⌜isTypedErr e⌝ := by
  iintro #He
  unfold isCtxErr
  icases He with (⟨-, %x, %hx, -⟩ | ⟨-, %hv⟩)
  · ipureintro; subst hx; exact errorString_is_error
  · ipureintro; subst hv; exact deadlineExceededError_is_error

/-- `&cancelCtxKey` converted to `any`: the key for which `Value` returns the
innermost enclosing `*cancelCtx`. -/
abbrev cancelCtxKeyAny [GoSemanticsFunctions] : GoInterface :=
  interface.mkOk (go.GoType.PointerType go.int) #(globalAddr context.cancelCtxKey)

end wps

/-! Being done, for programs with or without later credits: a package fact may use these. -/

section done
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- The context with ghost names `γ` is done (canceled or past its deadline). Persistent. -/
def ContextClosed (γ : ContextNames) : IProp GF :=
  dghostVar γ.closedGn .discard true

instance contextClosed_pers (γ : ContextNames) : Persistent (ContextClosed (GF := GF) γ) := by
  unfold ContextClosed; infer_instance

/-- `ch` (with channel names `γch`) is the Done channel of the context `s`: the context's
done cell holds `ch`, and either
* `ch` is a broadcast channel whose closing implies that `s` is done (`ContextClosed`) and
  `□ s.PDone` (the broadcast proposition `Q` is existential: a `*cancelCtx` whose channel is
  made by `Done()` uses `Q := s.PDone ∗ ContextClosed s.Done_gn`); or
* `ch` is closed (its state `Closed []` is in an invariant), and `s` is done: a `*cancelCtx`
  whose `cancel` runs before any `Done()` stores the shared, already closed `closedchan`.
Persistent. -/
def isContextDoneDef (s : ContextDesc (IProp GF)) (ch : GoChan) (γch : ChanNames) :
    IProp GF :=
  iprop(dghostVar s.Done_gn.doneGn .discard (some ch) ∗
    ((∃ Q : IProp GF, ownBroadcastChan ch γch Q .Unknown ∗
        □ (□ Q -∗ □ s.PDone ∗ ContextClosed s.Done_gn)) ∨
     (isChan ch γch Unit ∗ inv closedchanN (ownChan γch Unit (.Closed [])) ∗
        □ s.PDone ∗ ContextClosed s.Done_gn)))

@[irreducible] def isContextDone (s : ContextDesc (IProp GF)) (ch : GoChan)
    (γch : ChanNames) : IProp GF := isContextDoneDef s ch γch

theorem isContextDone_unseal : @isContextDone = @isContextDoneDef := by
  funext; with_unfolding_all rfl

instance isContextDone_pers (s : ContextDesc (IProp GF)) (ch : GoChan) (γch : ChanNames) :
    Persistent (isContextDone s ch γch) := by
  rw [isContextDone_unseal]; unfold isContextDoneDef; infer_instance

/-- `isContextDone` only depends on the descriptor's `Done_gn` and `PDone`. -/
theorem isContextDone_congr (s s' : ContextDesc (IProp GF)) (ch : GoChan) (γch : ChanNames)
    (h1 : s.Done_gn = s'.Done_gn) (h2 : s.PDone = s'.PDone) :
    isContextDone s ch γch ⊢ isContextDone s' ch γch := by
  rw [isContextDone_unseal]; unfold isContextDoneDef; rw [h1, h2]

/-! The internal state of a `*cancelCtx`. -/

/-- Namespace of the `*cancelCtx` invariants (`cancelCtxInv`). -/
def cancelCtxN : Namespace := nroot .@ "context.cancelCtx"

/-- The content of the `done` cell (`atomic.Value`): `nil` until the Done channel is
determined, then the channel as an `any`. -/
def doneAny (od : Option GoChan) : GoInterface :=
  match od with
  | none => interface.nil
  | some ch => interface.mkOk (go.GoType.ChannelType go.ChanDir.sendrecv (go.GoType.StructType []))
      #ch

/-- A descriptor with ghost names `γ` and Done proposition `P` (for `isContextDone`, which only
reads these two). -/
abbrev cdesc (γ : ContextNames) (P : IProp GF) : ContextDesc (IProp GF) :=
  ⟨∅, none, γ, P⟩

theorem isContextDone_of_broadcast (γ : ContextNames) (P : IProp GF) (ch : GoChan)
    (γch : ChanNames) :
    ⊢ dghostVar γ.doneGn .discard (some ch) -∗
      ownBroadcastChan ch γch iprop(P ∗ ContextClosed γ) .Unknown -∗
      isContextDone (cdesc γ P) ch γch := by
  rw [isContextDone_unseal]; unfold isContextDoneDef cdesc
  iintro #Hd #Hbc
  isplitl []
  · iexact Hd
  ileft
  iexists iprop(P ∗ ContextClosed γ)
  isplitl []
  · iexact Hbc
  imodintro
  iintro #⟨Hp, Hc⟩
  isplitl []
  · imodintro; iexact Hp
  · iexact Hc

end done

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- The Done channel `ch` of a `*cancelCtx` is not the shared `closedchan`, or the context is
done (`cancel` stores `closedchan` only once it is canceled). Persistent. -/
def doneFresh (γ : ContextNames) (P : IProp GF) (ch : GoChan) : IProp GF :=
  iprop((∃ cch : GoChan, globalAddr context.closedchan ↦□ cch ∗ ⌜ch ≠ cch⌝) ∨
    (□ P ∗ ContextClosed γ))

instance doneFresh_pers (γ : ContextNames) (P : IProp GF) (ch : GoChan) :
    Persistent (doneFresh γ P ch) := by
  unfold doneFresh; infer_instance

/-- The timeless part of `doneFresh`: the Done channel `ch` is not `closedchan`, or the context
is done. Persistent. -/
def doneFreshT (γ : ContextNames) (ch : GoChan) : IProp GF :=
  iprop((∃ cch : GoChan, globalAddr context.closedchan ↦□ cch ∗ ⌜ch ≠ cch⌝) ∨ ContextClosed γ)

instance doneFreshT_pers (γ : ContextNames) (ch : GoChan) :
    Persistent (doneFreshT (GF := GF) γ ch) := by
  unfold doneFreshT; infer_instance

instance doneFreshT_timeless (γ : ContextNames) (ch : GoChan) :
    Timeless (doneFreshT (GF := GF) γ ch) := by
  unfold doneFreshT ContextClosed; infer_instance

/-- The invariant of a `*cancelCtx` `c` with names `γ` and Done proposition `P`: the
`atomic.Value` cells `done` and `err`, which the Go code also reads without `c.mu`.
* `done` holds `doneAny od`; while `od = none`, half of the done cell `γ.doneGn` (the other
  half is in the lock invariant); once `od = some ch`, `isContextDone` for `ch` and
  `doneFresh` (`ch` is not `closedchan`, or the context is done).
* `err` holds `e`; while `e = nil`, half of the closed flag `γ.closedGn` (the other half is
  in the lock invariant); once set, `e` is a typed error, one of `X`'s, with `□ P` and
  `ContextClosed γ` (`X` is fixed when `c` is made: `CtxErrs.std (fun _ => True)` for a context that
  any context error may cancel, `CtxErrs.std (· = Canceled's value)` for a `WithCancel(Background())`
  child, which only its own `cancel` function cancels). `err` is written once (under `c.mu`, while it
  is `nil`), so a stored error stays. -/
def cancelCtxInv (c : Loc) (γ : ContextNames) (P : IProp GF) (X : CtxErrs GF) : IProp GF :=
  iprop(∃ (od : Option GoChan) (e : GoInterface),
    "Hdone" ∷ sync.atomic.ownValue (structFieldRef context.cancelCtx go!"done" c) (DFrac.own 1)
      (doneAny od) ∗
    "Hdg" ∷ (match od with
      | none => dghostVar γ.doneGn (.own (1 : Qp).half) (none : Option GoChan)
      | some ch => ∃ γch, isContextDone (cdesc γ P) ch γch ∗ doneFresh γ P ch) ∗
    "Herr" ∷ sync.atomic.ownValue (structFieldRef context.cancelCtx go!"err" c) (DFrac.own 1) e ∗
    "Hcg" ∷ (if e = interface.nil then dghostVar γ.closedGn (.own (1 : Qp).half) false
      else iprop(⌜isTypedErr e⌝ ∗ X.err e ∗ □ P ∗ ContextClosed γ)))

/-- The spec a parent `*cancelCtx` (with Done proposition `P`) keeps for each child `k` in its
`children` map: `k` is a `*cancelCtx`, a `*timerCtx` or an `*afterFuncCtx` (the only `canceler`s
`propagateCancel` is called with: go1.27.3 `src/context/context.go:279` `withCancel`, `:644`
`WithDeadlineCause`, `:330` `AfterFunc`; `children[child]` is set only at `:502`), and
`k.cancel(false, err, cause)` for a typed error `err` that is `Canceled`'s or `DeadlineExceeded`'s
value (`isCtxErr`), given `□ P`. The type makes the `cancel` method one of the package's own
(`context.Assumptions` pins it), so a context predicate claims no `cancel` of an unknown type. -/
def childCancelSpec (P : IProp GF) (k : GoInterface) : IProp GF :=
  match k with
  | .ok ki => iprop(⌜ki.ty = go.GoType.PointerType context.cancelCtx.ty ∨
      ki.ty = go.GoType.PointerType context.timerCtx.ty ∨
      ki.ty = go.GoType.PointerType context.afterFuncCtx.ty⌝ ∗
    □ (∀ (err cause : GoInterface) (Φ : val → IProp GF),
      ⌜isTypedErr err⌝ -∗ isCtxErr err -∗ □ P -∗ ▷ Φ #() -∗
      WP (App (App (App (Val #(methods ki.ty go!"cancel" ki.v)) (Val #false)) (Val #err))
        (Val #cause)) {{ Φ }}))
  | .nil => iprop(False)

instance childCancelSpec_pers (P : IProp GF) (k : GoInterface) :
    Persistent (childCancelSpec P k) := by
  unfold childCancelSpec; split <;> infer_instance

/-- `childCancelSpec` with the errors and causes the child accepts a parameter `X`: what a parent whose
errors are `X` keeps for each child. The cause is the one the child stores (`causeOf`). -/
def childCancelSpecX (X : CtxErrs GF) (P : IProp GF) (k : GoInterface) : IProp GF :=
  match k with
  | .ok ki => iprop(⌜ki.ty = go.GoType.PointerType context.cancelCtx.ty ∨
      ki.ty = go.GoType.PointerType context.timerCtx.ty ∨
      ki.ty = go.GoType.PointerType context.afterFuncCtx.ty⌝ ∗
    □ (∀ (err cause : GoInterface) (Φ : val → IProp GF),
      ⌜isTypedErr err⌝ -∗ X.err err -∗ X.cause (causeOf err cause) -∗ □ P -∗ ▷ Φ #() -∗
      WP (App (App (App (Val #(methods ki.ty go!"cancel" ki.v)) (Val #false)) (Val #err))
        (Val #cause)) {{ Φ }}))
  | .nil => iprop(False)

instance childCancelSpecX_pers (X : CtxErrs GF) (P : IProp GF) (k : GoInterface) :
    Persistent (childCancelSpecX X P k) := by
  unfold childCancelSpecX; split <;> infer_instance

/-- `childCancelSpec`, whose child accepts any context error and any cause, is a `childCancelSpecX`
for a parent whose errors are context errors. -/
theorem childCancelSpec_X (X : CtxErrs GF) (P : IProp GF) (k : GoInterface) :
    ⊢ CtxErrs.sub X (CtxErrs.std (fun _ => True)) -∗ childCancelSpec P k -∗ childCancelSpecX X P k := by
  cases k with
  | nil => simp only [childCancelSpec, childCancelSpecX]; iintro - H; iexact H
  | ok ki =>
    simp only [childCancelSpec, childCancelSpecX]
    iintro #Hsub ⟨%hty, #H⟩
    isplitl []
    · ipureintro; exact hty
    imodintro
    iintro %err %cause %Φ %herr #He - #Hp HΦ
    ihave #He' := CtxErrs.sub_std _ _ _ $$ Hsub He
    icases He' with ⟨#Hce, -⟩
    iapply H $$ %err %cause %Φ %herr Hce Hp HΦ

/-- `childCancelSpecX` is antitone in the errors and in the proposition its `cancel` needs. -/
theorem childCancelSpecX_mono (X X' : CtxErrs GF) (P Q : IProp GF) (k : GoInterface) :
    ⊢ CtxErrs.sub X' X -∗ □ (□ Q -∗ P) -∗ childCancelSpecX X P k -∗ childCancelSpecX X' Q k := by
  cases k with
  | nil => simp only [childCancelSpecX]; iintro - - H; iexact H
  | ok ki =>
    simp only [childCancelSpecX]
    iintro #Hsub #HQP ⟨%hty, #H⟩
    isplitl []
    · ipureintro; exact hty
    imodintro
    iintro %err %cause %Φ %herr #He #Hca #Hq HΦ
    ihave #He' := CtxErrs.sub_err _ _ _ $$ Hsub He
    ihave #Hca' := CtxErrs.sub_cause _ _ _ $$ Hsub Hca
    iapply H $$ %err %cause %Φ %herr He' Hca' [] HΦ
    imodintro; iapply HQP $$ Hq

/-- The `children` map of a `*cancelCtx` with the errors `X` that is not canceled: `nil`, or a map
whose keys all satisfy `childCancelSpecX X`. -/
def childrenInv (m : GoMap) (X : CtxErrs GF) (P : IProp GF) : IProp GF :=
  iprop(⌜m = map.nil⌝ ∨ ∃ M : GMap GoInterface Unit, ownMap m (DFrac.own 1) M ∗
    □ (∀ (k : GoInterface) (u : Unit), ⌜M !! k = some u⌝ -∗ childCancelSpecX X P k))

/-- The `cause` field of a `*cancelCtx` with the errors `X`: `nil` until the context is canceled, then
one of `X`'s causes (persistent). -/
def causeInv (X : CtxErrs GF) (closed : Bool) (cause : GoError) : IProp GF :=
  if closed then iprop(⌜cause ≠ interface.nil⌝ ∗ X.cause cause) else iprop(⌜cause = interface.nil⌝)

instance causeInv_persistent (X : CtxErrs GF) (closed : Bool) (cause : GoError) :
    Persistent (causeInv X closed cause) := by
  unfold causeInv; split <;> infer_instance

/-- Lock invariant of `c.mu` for a `*cancelCtx` `c`: the fields only accessed with `c.mu` held
(`children`, `cause`), and the other halves of the ghost cells of `cancelCtxInv`: `closed` is
whether `c` is canceled (then `cause` is set, to one of `X`'s causes; until then it is `nil`); until
then, the children (`childrenInv`) and, once the Done channel
`ch` is made (by `Done()`), the right to close it (`ownBroadcastChan .. .Pending`). A canceled
`c` has a Done channel (`cancel` stores `closedchan` if there is none). `R`: the fields of an
enclosing struct that `c.mu` also protects (a `*timerCtx`'s `timer`; `True` for a plain
`*cancelCtx`). -/
def cancelCtxLockInv (c : Loc) (γ : ContextNames) (P R : IProp GF) (X : CtxErrs GF) : IProp GF :=
  iprop(∃ (children : GoMap) (cause : GoError) (od : Option GoChan) (closed : Bool),
    "children" ∷ structFieldRef context.cancelCtx go!"children" c ↦ children ∗
    "cause" ∷ structFieldRef context.cancelCtx go!"cause" c ↦ cause ∗
    "#Hcau" ∷ causeInv X closed cause ∗
    "Hcl" ∷ (if closed then iprop(ContextClosed γ ∗ ⌜children = map.nil⌝)
      else iprop(dghostVar γ.closedGn (.own (1 : Qp).half) false ∗ childrenInv children X P)) ∗
    "Hod" ∷ (match od with
      | none => iprop(dghostVar γ.doneGn (.own (1 : Qp).half) (none : Option GoChan) ∗
          ⌜closed = false⌝)
      | some ch => iprop(dghostVar γ.doneGn .discard (some ch) ∗
          (if closed then iprop(True)
           else ∃ γch, ownBroadcastChan ch γch iprop(P ∗ ContextClosed γ) .Pending))) ∗
    "HR" ∷ R)

/-- `c` is a (shared) `*cancelCtx` with ghost names `γ`, Done proposition `P`, extra lock
resource `R` (`cancelCtxLockInv`) and errors `X` (`cancelCtxInv`); it carries `context`'s
`isClosedchanInit` (`"#Hcci"`), which its methods need. -/
def isCancelCtxOfRX (c : Loc) (γ : ContextNames) (P R : IProp GF) (X : CtxErrs GF) : IProp GF :=
  iprop("#Hmu" ∷ (∃ γm, sync.isMutex γm (structFieldRef context.cancelCtx go!"mu" c)
      (cancelCtxLockInv c γ P R X)) ∗
    "#Hinv" ∷ inv cancelCtxN (cancelCtxInv c γ P X) ∗
    "#Hcci" ∷ isClosedchanInit)

instance isCancelCtxOfRX_pers (c : Loc) (γ : ContextNames) (P R : IProp GF)
    (X : CtxErrs GF) : Persistent (isCancelCtxOfRX c γ P R X) := by
  unfold isCancelCtxOfRX; infer_instance

/-- `isCancelCtxOfRX` for the context errors `A` allows. -/
abbrev isCancelCtxOfRA (c : Loc) (γ : ContextNames) (P R : IProp GF) (A : GoInterface → Prop) :
    IProp GF :=
  isCancelCtxOfRX c γ P R (CtxErrs.std A)

/-- `isCancelCtxOfRX` for a `*cancelCtx` that may be cancelled with any context error: a
`*timerCtx`'s embedded `cancelCtx` (`R` is its `timer`, `timerR`). -/
abbrev isCancelCtxOfR (c : Loc) (γ : ContextNames) (P R : IProp GF) : IProp GF :=
  isCancelCtxOfRA c γ P R (fun _ => True)

/-- `c` is a (shared) `*cancelCtx` with ghost names `γ`, Done proposition `P` and errors `X` (for some
extra lock resource, `isCancelCtxOfRX`): what its `cancel` needs (`context.cancelCtx.cancel.spec`, for
an error and a cause of `X`), and its `Err()` returns an error of `X`. -/
def isCancelCtxOfX (c : Loc) (γ : ContextNames) (P : IProp GF) (X : CtxErrs GF) : IProp GF :=
  iprop(∃ R : IProp GF, isCancelCtxOfRX c γ P R X)

instance isCancelCtxOfX_pers (c : Loc) (γ : ContextNames) (P : IProp GF)
    (X : CtxErrs GF) : Persistent (isCancelCtxOfX c γ P X) := by
  unfold isCancelCtxOfX; infer_instance

/-- `isCancelCtxOfX` for the context errors `A` allows. -/
abbrev isCancelCtxOfA (c : Loc) (γ : ContextNames) (P : IProp GF) (A : GoInterface → Prop) :
    IProp GF :=
  isCancelCtxOfX c γ P (CtxErrs.std A)

/-- `c` is a (shared) `*cancelCtx` with ghost names `γ` and Done proposition `P` (for some extra
lock resource and some errors that are context errors): what its methods other than `cancel`
need, and what a context's `Value(&cancelCtxKey)` and `parentCancelCtx` find. It gives no right to
call `c.cancel`: the cancellations of `c` get theirs (`isCancelCtxOfX`) when `c` is made. -/
def isCancelCtxOf (c : Loc) (γ : ContextNames) (P : IProp GF) : IProp GF :=
  iprop(∃ X : CtxErrs GF, isCancelCtxOfX c γ P X ∗ CtxErrs.sub X (CtxErrs.std (fun _ => True)))

instance isCancelCtxOf_pers (c : Loc) (γ : ContextNames) (P : IProp GF) :
    Persistent (isCancelCtxOf c γ P) := by
  unfold isCancelCtxOf; infer_instance

theorem isCancelCtxOfRX_X (c : Loc) (γ : ContextNames) (P R : IProp GF) (X : CtxErrs GF) :
    isCancelCtxOfRX c γ P R X ⊢ isCancelCtxOfX c γ P X := by
  unfold isCancelCtxOfX
  iintro H
  iexists R
  iexact H

theorem isCancelCtxOfRA_A (c : Loc) (γ : ContextNames) (P R : IProp GF)
    (A : GoInterface → Prop) :
    isCancelCtxOfRA c γ P R A ⊢ isCancelCtxOfA c γ P A :=
  isCancelCtxOfRX_X c γ P R _

theorem isCancelCtxOfR_A (c : Loc) (γ : ContextNames) (P R : IProp GF) :
    isCancelCtxOfR c γ P R ⊢ isCancelCtxOfA c γ P (fun _ => True) :=
  isCancelCtxOfRX_X c γ P R _

theorem isCancelCtxOfX_of (c : Loc) (γ : ContextNames) (P : IProp GF) (X : CtxErrs GF) :
    ⊢ CtxErrs.sub X (CtxErrs.std (fun _ => True)) -∗ isCancelCtxOfX c γ P X -∗
      isCancelCtxOf c γ P := by
  unfold isCancelCtxOf
  iintro #Hs #H
  iexists X
  iframe #

theorem isCancelCtxOfA_of (c : Loc) (γ : ContextNames) (P : IProp GF) (A : GoInterface → Prop) :
    isCancelCtxOfA c γ P A ⊢ isCancelCtxOf c γ P := by
  iintro #H
  iapply isCancelCtxOfX_of $$ [] H
  iapply CtxErrs.std_sub

theorem isCancelCtxOfR_of (c : Loc) (γ : ContextNames) (P R : IProp GF) :
    isCancelCtxOfR c γ P R ⊢ isCancelCtxOf c γ P := by
  iintro #H
  iapply isCancelCtxOfA_of c γ P (fun _ => True)
  iapply isCancelCtxOfR_A $$ H

theorem isCancelCtxOfX_closedchan (c : Loc) (γ : ContextNames) (P : IProp GF) (X : CtxErrs GF) :
    isCancelCtxOfX c γ P X ⊢ isClosedchanInit := by
  iintro #Hc
  iunfold isCancelCtxOfX at Hc
  icases Hc with ⟨%R, #Hc⟩
  iunfold isCancelCtxOfRX at Hc
  icases Hc with ⟨-, -, #Hcci⟩
  iexact Hcci

theorem isCancelCtxOf_closedchan (c : Loc) (γ : ContextNames) (P : IProp GF) :
    isCancelCtxOf c γ P ⊢ isClosedchanInit := by
  iintro #Hc
  iunfold isCancelCtxOf at Hc
  icases Hc with ⟨%X, #Hc, -⟩
  iapply isCancelCtxOfX_closedchan $$ Hc

/-- `c` is a (shared) `*cancelCtx`. -/
def isCancelCtx (c : Loc) : IProp GF :=
  iprop(∃ (γ : ContextNames) (P : IProp GF), isCancelCtxOf c γ P)

instance isCancelCtx_pers (c : Loc) : Persistent (isCancelCtx (GF := GF) c) := by
  unfold isCancelCtx; infer_instance

/-- The context `ctx` (described by `s`) is a `*cancelCtx` made by `WithCancel`, with the ghost
names and Done proposition of `s`: what `wp_WithCancel` needs of its parent. Persistent. -/
def isCancelCtxCtx (ctx : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop(∃ p : Loc, ⌜ctx = interface.mk (go.GoType.PointerType context.cancelCtx.ty) #p⌝ ∗
    isCancelCtxOf p s.Done_gn s.PDone)

instance isCancelCtxCtx_pers (ctx : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    Persistent (isCancelCtxCtx (GF := GF) ctx s) := by
  unfold isCancelCtxCtx; infer_instance

/-- The result of `Value(&cancelCtxKey)`: if it is a `*cancelCtx`, then it is a
valid one. -/
def isCancelCtxAny (v : GoInterface) : IProp GF :=
  match v with
  | interface.ok ii =>
    if ii.ty = go.GoType.PointerType context.cancelCtx.ty then
      iprop(∃ c : Loc, ⌜ii.v = #c⌝ ∗ isCancelCtx c)
    else iprop(True)
  | interface.nil => iprop(True)

instance isCancelCtxAny_pers (v : GoInterface) : Persistent (isCancelCtxAny (GF := GF) v) := by
  unfold isCancelCtxAny
  split
  · split <;> infer_instance
  · infer_instance

/-- The context `Background()` returns: a `backgroundCtx{}` as a `Context`. Its `Done()` is
`nil` (it is never canceled), so it is not an `isContext`; `wp_WithCancel_Background` derives a
cancelable context from it. -/
abbrev backgroundCtxVal : GoInterfaceOk :=
  interface.mk backgroundCtx.ty #(zero_val backgroundCtx)

/-- The context `TODO()` returns: a `todoCtx{}` as a `Context`. Like `Background()`'s, its
`Done()` is `nil` (both embed `emptyCtx`), so it is not an `isContext`. -/
abbrev todoCtxVal : GoInterfaceOk :=
  interface.mk todoCtx.ty #(zero_val todoCtx)

/-- The `Context` field of a `*cancelCtx` (its parent, written once by `propagateCancel`). -/
abbrev ctxField [GoSemanticsFunctions] (c : Loc) : Loc :=
  structFieldRef context.cancelCtx go!"Context" c

/-- The `cancelCtx` embedded in the `*timerCtx` `c`. -/
abbrev tcc [GoSemanticsFunctions] (c : Loc) : Loc :=
  structFieldRef context.timerCtx go!"cancelCtx" c

/-- The `Context` field of the `*valueCtx` `p`. -/
abbrev vctxField [GoSemanticsFunctions] (p : Loc) : Loc :=
  structFieldRef context.valueCtx go!"Context" p

/-- The types whose fields `context.value` reads directly (or returns `nil` for), instead of
calling their `Value` method. -/
def valueSpecialTypes : List go.GoType :=
  [go.GoType.PointerType valueCtx.ty, go.GoType.PointerType cancelCtx.ty, withoutCancelCtx.ty,
   go.GoType.PointerType timerCtx.ty, backgroundCtx.ty, todoCtx.ty]

/-- Comparing `k` with `key` (as `any`, either way round) does not panic: when both hold values of
the same dynamic type, that type's comparison of them is equality of values. -/
def keyEqOk (k key : GoInterface) : IProp GF :=
  iprop(□ ∀ (ki kk : GoInterfaceOk) (Φ : val → IProp GF),
    ⌜(k = GoInterface.ok ki ∧ key = GoInterface.ok kk ∨ k = GoInterface.ok kk ∧
      key = GoInterface.ok ki) ∧ ki.ty = kk.ty⌝ -∗
    Φ #(decide (ki.v = kk.v)) -∗
    WP gl(CheckComparable ki.ty #() ;; GoOp GoEquals ki.ty glv((ki.v, kk.v))) {{ Φ }})

instance keyEqOk_persistent (k key : GoInterface) : Persistent (keyEqOk (GF := GF) k key) := by
  unfold keyEqOk; infer_instance

/-- `k` is not a `*int` key, so comparing it with `&cancelCtxKey` (as `any`) is `false` without
comparing pointers. -/
def notIntPtrKey (k : GoInterface) : Prop :=
  ∀ ki : GoInterfaceOk, k = GoInterface.ok ki → ki.ty ≠ go.GoType.PointerType go.int

/-- One link of the chain `context.value` walks. -/
inductive CtxLink where
  | cancel (c : Loc)
  | timer (c : Loc)
  | valCtx (p : Loc) (key val : GoInterface)

/-- **A context `x` of another type answers `k` with a result satisfying `R`, as its own `Value`
says**: `x` is none of the types `context.value` handles itself (`valueSpecialTypes`), and its
`Value` method, called with `k`, returns such a result. A fact about a context the caller
supplied, whose `Value` method the caller specifies (`callerSupplied`): the specs of the package
only pass it on. Persistent. -/
def foreignCtxValue (x : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) : IProp GF :=
  callerSupplied iprop(⌜x.ty ∉ valueSpecialTypes⌝ ∗
    □ ∀ Φ : val → IProp GF, ▷ (∀ v : GoInterface, ⌜R v⌝ -∗ Φ #v) -∗
      WP (App (Val #(methods x.ty go!"Value" x.v)) (Val #k)) {{ Φ }})

instance foreignCtxValue_persistent (x : GoInterfaceOk) (k : GoInterface)
    (R : GoInterface → Prop) : Persistent (foreignCtxValue (GF := GF) x k R) := by
  unfold foreignCtxValue callerSupplied; infer_instance

/-- `foreignCtxValue`, unfolded. -/
theorem foreignCtxValue_eq (x : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) :
    foreignCtxValue (GF := GF) x k R = iprop(⌜x.ty ∉ valueSpecialTypes⌝ ∗
      □ ∀ Φ : val → IProp GF, ▷ (∀ v : GoInterface, ⌜R v⌝ -∗ Φ #v) -∗
        WP (App (Val #(methods x.ty go!"Value" x.v)) (Val #k)) {{ Φ }}) := rfl

theorem foreignCtxValue_intro (x : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) :
    iprop(⌜x.ty ∉ valueSpecialTypes⌝ ∗
      □ ∀ Φ : val → IProp GF, ▷ (∀ v : GoInterface, ⌜R v⌝ -∗ Φ #v) -∗
        WP (App (Val #(methods x.ty go!"Value" x.v)) (Val #k)) {{ Φ }}) ⊢
      foreignCtxValue (GF := GF) x k R := .rfl

theorem foreignCtxValue_elim (x : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) :
    foreignCtxValue (GF := GF) x k R ⊢ iprop(⌜x.ty ∉ valueSpecialTypes⌝ ∗
      □ ∀ Φ : val → IProp GF, ▷ (∀ v : GoInterface, ⌜R v⌝ -∗ Φ #v) -∗
        WP (App (Val #(methods x.ty go!"Value" x.v)) (Val #k)) {{ Φ }}) := .rfl

/-- `x` is the head of the chain `l` of contexts `value(x, k)` walks, ending at a root whose
answer satisfies `R` (persistent). The roots: `Background()` or `TODO()` (`nil`); a context of
another type, with its own `Value` spec, supplied by the caller (`foreignCtxValue`); or, at the key `&cancelCtxKey` only, a `*cancelCtx` `c`
(which answers `c`) or a `*timerCtx` `c` (which answers its embedded `*cancelCtx`, `tcc c`). -/
def ctxChain (k : GoInterface) (R : GoInterface → Prop) : GoInterfaceOk → List CtxLink → IProp GF
  | x, [] =>
      iprop(⌜(x = backgroundCtxVal ∨ x = todoCtxVal) ∧ R interface.nil⌝ ∨
        foreignCtxValue x k R ∨
        ⌜k = cancelCtxKeyAny ∧ ∃ c : Loc,
          (x = interface.mk (go.GoType.PointerType cancelCtx.ty) #c ∧
            R (interface.mkOk (go.GoType.PointerType cancelCtx.ty) #c)) ∨
          (x = interface.mk (go.GoType.PointerType timerCtx.ty) #c ∧
            R (interface.mkOk (go.GoType.PointerType cancelCtx.ty) #(tcc c)))⌝)
  | x, .cancel c :: l =>
      iprop(⌜x = interface.mk (go.GoType.PointerType cancelCtx.ty) #c ∧ notIntPtrKey k⌝ ∗
        ∃ p : GoInterfaceOk, ctxField c ↦□ (interface.ok p : GoInterface) ∗ ctxChain k R p l)
  | x, .timer c :: l =>
      iprop(⌜x = interface.mk (go.GoType.PointerType timerCtx.ty) #c ∧ notIntPtrKey k⌝ ∗
        ∃ p : GoInterfaceOk, ctxField (tcc c) ↦□ (interface.ok p : GoInterface) ∗
          ctxChain k R p l)
  | x, .valCtx q key val :: l =>
      iprop(⌜x = interface.mk (go.GoType.PointerType valueCtx.ty) #q⌝ ∗
        ∃ p : GoInterfaceOk, vctxField q ↦□ (interface.ok p : GoInterface) ∗
          structFieldRef context.valueCtx go!"key" q ↦□ key ∗
          structFieldRef context.valueCtx go!"val" q ↦□ val ∗ keyEqOk k key ∗
          (if k = key then iprop(⌜R val⌝) else ctxChain k R p l))

instance ctxChain_persistent (k : GoInterface) (R : GoInterface → Prop) (x : GoInterfaceOk)
    (l : List CtxLink) : Persistent (ctxChain (GF := GF) k R x l) := by
  induction l generalizing x with
  | nil => unfold ctxChain; infer_instance
  | cons a l ih =>
    cases a with
    | cancel c => unfold ctxChain; infer_instance
    | timer c => unfold ctxChain; infer_instance
    | valCtx q key val =>
      unfold ctxChain
      by_cases h : k = key
      · simp only [h, ite_true]; infer_instance
      · simp only [h, ite_false]; infer_instance

/-- **`x.Value(k)` and `context.value(x, k)` return a result satisfying `R`** (persistent). -/
def ctxValue (x : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) : IProp GF :=
  iprop(∃ l : List CtxLink, ctxChain k R x l)

/-- **`child` answers every key that is not a `*int` as `parent` does** (persistent): what
`WithCancel(parent)` and the deadline constructors give of the new context. -/
def ctxValueFrom (parent child : GoInterfaceOk) : IProp GF :=
  iprop(□ ∀ (k : GoInterface) (R : GoInterface → Prop), ⌜notIntPtrKey k⌝ -∗
    ctxValue parent k R -∗ ctxValue child k R)

instance ctxValueFrom_persistent (parent child : GoInterfaceOk) :
    Persistent (ctxValueFrom (GF := GF) parent child) := by
  unfold ctxValueFrom; infer_instance

instance ctxValue_persistent (x : GoInterfaceOk) (k : GoInterface) (R : GoInterface → Prop) :
    Persistent (ctxValue (GF := GF) x k R) := by
  unfold ctxValue; infer_instance

/-- **The innermost `*cancelCtx` of the context `x` (described by `s`)** (persistent): both
`value(x, &cancelCtxKey)` and `x.Value(&cancelCtxKey)` return the `*cancelCtx` `pc`, whose ghost
names are `s`'s (so its Done channel is `x`'s) and whose Done proposition `Pp` gives `s`'s. The chain
form (`ctxValue`) of what `isContext`'s `"#HValue"` and `"#HParentCC"` say in WP form, and a clause of
`isContext` (`"#HInner"`): `context.value`, which a `*valueCtx` child's `Value` and `parentCancelCtx`
run, walks the chain rather than calling `x.Value`, so only this form crosses a `*valueCtx`
(`ValueCtxContext.lean`). -/
def innerCancelCtx (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop(∃ (pc : Loc) (Pp : IProp GF),
    ctxValue x cancelCtxKeyAny (· = interface.mkOk (go.GoType.PointerType cancelCtx.ty) #pc) ∗
    isCancelCtxOf pc s.Done_gn Pp ∗ □ (□ Pp -∗ s.PDone))

instance innerCancelCtx_persistent (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    Persistent (innerCancelCtx (GF := GF) x s) := by
  unfold innerCancelCtx; infer_instance

/-- `innerCancelCtx` depends on the descriptor's `Done_gn` and is monotone in its `PDone`. -/
theorem innerCancelCtx_weaken (x : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (s' : ContextDesc (IProp GF)) (hγ : s.Done_gn = s'.Done_gn) :
    ⊢ □ (s.PDone -∗ s'.PDone) -∗ innerCancelCtx x s -∗ innerCancelCtx x s' := by
  iintro #HP #Hi
  unfold innerCancelCtx
  icases Hi with ⟨%pc, %Pp, #Hv, #Hc, #Hw⟩
  iexists pc, Pp
  rw [← hγ]
  iframe #
  imodintro
  iintro #Hp
  iapply HP
  iapply Hw $$ Hp

/-- The time `t` that `Deadline()` returns, for a context with the deadline `dl`: the deadline. Without one
(`none`) it is any time: `Deadline()` returns `ok = false`, and Go promises nothing of the time then
(`context.Background()` returns the zero time, but a context type of another package may not). -/
def deadlineTime (dl : Option time.Time) (t : time.Time) : Prop :=
  match dl with
  | none => True
  | some d => t = d

def isContextDef (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop(
  "#HDeadline" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ t : time.Time, ⌜deadlineTime s.Deadline t⌝ -∗
          Φ (PairV #t #(match s.Deadline with | none => false | some _ => true))) -∗
      WP (App (Val #(methods c.ty go!"Deadline" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDone" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ (ch : GoChan) (γch : ChanNames), isContextDone s ch γch -∗ Φ #ch) -∗
      WP (App (Val #(methods c.ty go!"Done" c.v)) (Val #())) {{ Φ }}) ∗
  "#HErr" ∷
    (∀ cl : Broadcast, □ (∀ Φ : val → IProp GF,
      (match cl with
       | .Done => ContextClosed s.Done_gn
       | _ => iprop(True)) -∗
      ▷ (∀ err : GoInterface,
          (match cl with
           | .Done => iprop(⌜err ≠ interface.nil⌝)
           | _ => if err = interface.nil then iprop(True)
                  else iprop(□ s.PDone ∗ ContextClosed s.Done_gn)) -∗
          (if err = interface.nil then iprop(True) else isCtxErr err) -∗
          Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }})) ∗
  "#HValue" ∷
    □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ v : GoInterface, isCancelCtxAny v -∗ Φ #v) -∗
      WP (App (Val #(methods c.ty go!"Value" c.v)) (Val #cancelCtxKeyAny)) {{ Φ }}) ∗
  "#HErrDone" ∷
    □ (∀ Φ : val → IProp GF, ContextClosed s.Done_gn -∗
      ▷ (∀ err : GoInterface, ⌜isTypedErr err⌝ -∗ isCtxErr err -∗ □ s.PDone -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
  "#HDoneFresh" ∷
    □ (∀ ch : GoChan, dghostVar s.Done_gn.doneGn .discard (some ch) ={⊤}=∗
      doneFreshT s.Done_gn ch) ∗
  "#HParentCC" ∷ (⌜c.ty ≠ context.stopCtx.ty⌝ ∗
    □ (∀ (ch cch : GoChan) (Φ : val → IProp GF),
      dghostVar s.Done_gn.doneGn .discard (some ch) -∗
      globalAddr context.closedchan ↦□ cch -∗ ⌜ch ≠ cch⌝ -∗
      ▷ (∀ (p : Loc) (γp : ContextNames) (Pp : IProp GF),
          isCancelCtxOf p γp Pp -∗ □ (□ Pp -∗ s.PDone) -∗ Φ (PairV #p #true)) -∗
      WP (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok c))) {{ Φ }})) ∗
  "#HClosedchan" ∷ isClosedchanInit ∗
  "#HInner" ∷ innerCancelCtx c s)

/-- `c` is a valid context described by `s` (not sealed). See the file header:
* `"#HDeadline"`: `Deadline()` returns the deadline of `s` and `true`, or some time and `false`
  (`deadlineTime`).
* `"#HDone"` returns some channel `ch` with `isContextDone s ch γch`, which carries the
  broadcast-channel knowledge about the Done channel.
* `"#HErr"` is Go's contract of `Err()`: it takes `ContextClosed s.Done_gn` (precondition,
  only for `cl = Done`; the error is then not `nil`) and gives, for a non-nil error,
  `□ s.PDone ∗ ContextClosed s.Done_gn` and that the error is `Canceled`'s or
  `DeadlineExceeded`'s value (`isCtxErr`; a separate premise of the continuation, for any `cl`).
* `"#HValue"` only specifies the key `&cancelCtxKey`; the `Values` field of `ContextDesc` is
  unused.
* `"#HErrDone"`: once the context is done, `Err()` returns a typed error (`isTypedErr`) that is
  `Canceled`'s or `DeadlineExceeded`'s value (`isCtxErr`), which a child's `cancel` stores (and
  its `Err()` type-asserts to `error`), and `□ s.PDone` (why it is done), which a child canceled
  at once by `propagateCancel` (its parent already done) gets.
* `"#HDoneFresh"`: the Done channel `ch` (once known) is not `closedchan`, or the context is
  done.
* `"#HParentCC"`: `c` is not a `stopCtx`, and `parentCancelCtx(c)` finds a `*cancelCtx` `p` once
  the Done channel `ch` is known (and is not `closedchan`), whose Done proposition `Pp` gives
  `c`'s once `p` is canceled (`□ (□ Pp -∗ s.PDone)`). Go's `parentCancelCtx` returns `p` only when
  `p`'s Done channel is `c`'s (`pdone == done`), so `p`'s cancellation closes `c`'s Done channel,
  and what `p.cancel` needs (`□ Pp`) must give what `c`'s closing promises (`□ s.PDone`); the
  wand is how the model states that. So `propagateCancel(c, child)` registers `child` with that
  `*cancelCtx` (where `p.cancel` cancels it with `□ s.PDone`), or cancels it at once, and never
  reaches its branches for other parents (an `afterFuncer`, whose type assertion the model cannot
  decide, or the goroutine), nor does `removeChild(c, child)` reach its `stopCtx` branch. True of
  the contexts this file makes (`*cancelCtx`, with `Pp = s.PDone`; `*timerCtx`, with
  `s.PDone = True`).
* `"#HClosedchan"`: `context`'s `isClosedchanInit`.
* `"#HInner"`: `c`'s innermost `*cancelCtx` (`innerCancelCtx`), the chain form of `"#HValue"` and
  `"#HParentCC"`: `value(c, &cancelCtxKey)` returns it, so a `*valueCtx` over `c` is a context
  (`isContext_valueCtx`) whatever `c`'s type. True of the contexts this file makes: a `*cancelCtx` is
  its own, a `*timerCtx`'s is its embedded one, a `*valueCtx` has its parent's. (`"#HValue"` and
  `"#HParentCC"` follow from it and `"#HDone"`, `ctxValue_Value` and `wp_parentCancelCtx_inner_of`;
  they are kept so that their users need no `atomic.Value` spec.) -/
abbrev isContext (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  isContextDef c s

instance isContext_pers (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    Persistent (isContext c s) := by
  unfold isContext isContextDef; infer_instance

/-- `Done()` returns the context's Done channel (`isContextDone`): the law for calling it without
destructuring `isContext`. -/
theorem isContext_Done (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isContext c s ⊢
      {{ True }} (App (Val #(methods c.ty go!"Done" c.v)) (Val #()))
      {{ (ch : GoChan) (γch : ChanNames), RET #ch; isContextDone s ch γch }} := by
  unfold isContext isContextDef
  iintro ⟨-, #HDone, -⟩
  iexact HDone

/-! Client lemmas for the Done channel (clients use them instead of `ownBroadcastChan`
lemmas). -/

theorem isContextDone_is_chan (s : ContextDesc (IProp GF)) (ch : GoChan) (γch : ChanNames) :
    isContextDone s ch γch ⊢ isChan ch γch Unit := by
  rw [isContextDone_unseal]; unfold isContextDoneDef
  iintro ⟨-, (⟨%Q, #Hbc, -⟩ | ⟨#Hch, -⟩)⟩
  · iapply ownBroadcastChan_is_chan $$ Hbc
  · iexact Hch

/-- Successive `Done()` calls return the same channel. -/
theorem isContextDone_agree (s : ContextDesc (IProp GF)) (ch1 ch2 : GoChan)
    (γ1 γ2 : ChanNames) :
    isContextDone s ch1 γ1 ∗ isContextDone s ch2 γ2 ⊢ ⌜ch1 = ch2⌝ := by
  rw [isContextDone_unseal]; unfold isContextDoneDef
  iintro ⟨⟨H1, -⟩, ⟨H2, -⟩⟩
  ihave %h := dghostVar_agree _ _ _ _ _ $$ H1 H2
  ipureintro; exact Option.some.inj h

/-- A receive from a channel whose state `Closed []` is in an invariant returns at once. -/
theorem closed_chan_receive (γ : ChanNames) (Φ : Unit → Bool → IProp GF) :
    ⊢ inv closedchanN (ownChan γ Unit (.Closed [])) -∗ Φ () false -∗ recvAu γ Unit Φ := by
  iintro #Hinv HΦ
  unfold recvAu
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists .Closed []
  iframe Hi
  dsimp only
  iintro Hch
  imod Hmask with -
  imod Hclose $$ Hch with -
  imodintro
  iexact HΦ

/-- A nonblocking receive from a channel whose state `Closed []` is in an invariant is ready. -/
theorem closed_chan_nonblocking_receive (γ : ChanNames) (Φ : Unit → Bool → IProp GF)
    (Φnotready : IProp GF) :
    ⊢ inv closedchanN (ownChan γ Unit (.Closed [])) -∗ Φ () false -∗
      nonblockingRecvAuAlt γ Unit Φ Φnotready := by
  iintro #Hinv HΦ
  unfold nonblockingRecvAuAlt
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists .Closed []
  iframe Hi
  dsimp only
  iintro Hch
  imod Hmask with -
  imod Hclose $$ Hch with -
  imodintro
  iexact HΦ

/-- Receiving from the Done channel (e.g. as a `select` case) returns only once the context is
done. -/
theorem isContextDone_receive (s : ContextDesc (IProp GF)) (ch : GoChan) (γch : ChanNames)
    (Φ : Unit → Bool → IProp GF) :
    ⊢ isContextDone s ch γch -∗
      (□ s.PDone ∗ ContextClosed s.Done_gn -∗ Φ () false) -∗
      recvAu γch Unit Φ := by
  rw [isContextDone_unseal]; unfold isContextDoneDef
  iintro ⟨-, (⟨%Q, #Hbc, #HQ⟩ | ⟨-, #Hinv, #Hp, #Hc⟩)⟩ HΦ
  · iapply broadcast_chan_receive _ _ _ _ _ $$ Hbc
    iintro ⟨#Hq, -⟩
    iapply HΦ
    iapply HQ $$ Hq
  · iapply closed_chan_receive $$ Hinv
    iapply HΦ
    iframe #

/-- Variant of `ownBroadcastChan_nonblocking_receive` (for `Unknown`) that hands out the
broadcast proposition directly (no later credit needed). -/
theorem broadcast_chan_nonblocking_receive_Q (ch : GoChan) (γ : ChanNames) (Q : IProp GF)
    (Φ : Unit → Bool → IProp GF) (Φnotready : IProp GF) :
    ⊢ ownBroadcastChan ch γ Q .Unknown -∗
      ((□ Q -∗ Φ () false) ∧ Φnotready) -∗
      nonblockingRecvAuAlt γ Unit Φ Φnotready := by
  iintro Hown HΦ
  icases ownBroadcastChan_open _ _ _ _ $$ Hown with ⟨%γch, #Hint, -⟩
  ihave #Hinv := isBroadcastChanInternal_inv _ _ _ _ $$ Hint
  unfold nonblockingRecvAuAlt
  iapply ncfupd_of_fupd
  iinv Hinv with Hi Hclose
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  unfold broadcastInv
  icases Hi with ⟨%st, Hch, Hs⟩
  iexists st
  iframe Hch
  rcases st with (_ | ⟨_, _⟩) | _ | _ | _ | _ | _ | (_ | ⟨_, _⟩)
  all_goals dsimp only
  case Idle =>
    iintro Hch
    imod Hmask with -
    icases HΦ with ⟨-, HΦ⟩
    imod Hclose $$ [Hch Hs] with -
    · inext; iexists .Idle; dsimp only; iframe
    imodintro
    iexact HΦ
  case RcvPending =>
    iintro Hch
    imod Hmask with -
    icases HΦ with ⟨-, HΦ⟩
    imod Hclose $$ [Hch Hs] with -
    · inext; iexists .RcvPending; dsimp only; iframe
    imodintro
    iexact HΦ
  case Closed.nil =>
    icases Hs with ⟨#HQ, #Hs⟩
    iintro Hch
    imod Hmask with -
    icases HΦ with ⟨HΦ, -⟩
    imod Hclose $$ [Hch] with -
    · inext; iexists .Closed []; dsimp only; iframe Hch
      isplitl []
      · imodintro; iexact HQ
      · iexact Hs
    imodintro
    iapply HΦ $$ HQ
  all_goals (iexfalso; iexact Hs)

theorem isContextDone_nonblocking_receive (s : ContextDesc (IProp GF)) (ch : GoChan)
    (γch : ChanNames) (Φ : Unit → Bool → IProp GF) (Φnotready : IProp GF) :
    ⊢ isContextDone s ch γch -∗
      ((□ s.PDone ∗ ContextClosed s.Done_gn -∗ Φ () false) ∧ Φnotready) -∗
      nonblockingRecvAuAlt γch Unit Φ Φnotready := by
  rw [isContextDone_unseal]; unfold isContextDoneDef
  iintro ⟨-, (⟨%Q, #Hbc, #HQ⟩ | ⟨-, #Hinv, #Hp, #Hc⟩)⟩ HΦ
  · iapply broadcast_chan_nonblocking_receive_Q _ _ _ _ _ $$ Hbc
    isplit
    · iintro #Hq
      icases HΦ with ⟨HΦ, -⟩
      iapply HΦ
      iapply HQ $$ Hq
    · icases HΦ with ⟨-, HΦ⟩
      iexact HΦ
  · iapply closed_chan_nonblocking_receive $$ Hinv
    icases HΦ with ⟨HΦ, -⟩
    iapply HΦ
    iframe #

/-- The Done proposition can be weakened. -/
theorem isContextDone_weaken (s : ContextDesc (IProp GF)) (P' : IProp GF) (ch : GoChan)
    (γch : ChanNames) :
    ⊢ □ (s.PDone -∗ P') -∗ isContextDone s ch γch -∗
      isContextDone { s with PDone := P' } ch γch := by
  rw [isContextDone_unseal]; unfold isContextDoneDef
  iintro #HP ⟨#Hd, (⟨%Q, #Hbc, #HQ⟩ | ⟨#Hch, #Hinv, #Hp, #Hc⟩)⟩
  · isplitl []
    · iexact Hd
    ileft
    iexists Q
    isplitl []
    · iexact Hbc
    imodintro
    iintro #Hq
    icases HQ $$ Hq with ⟨#Hp, #Hc⟩
    isplitl []
    · imodintro; iapply HP $$ Hp
    · iexact Hc
  · isplitl []
    · iexact Hd
    iright
    iframe #
    imodintro; iapply HP $$ Hp

theorem isContext_weaken (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) (P' : IProp GF) :
    ⊢ □ (s.PDone -∗ P') -∗ isContext c s -∗ isContext c { s with PDone := P' } := by
  unfold isContext isContextDef
  iintro #HP ⟨#HDeadline, #HDone, #HErr, #HValue, #HErrDone, #HDoneFresh, #HParentCC, #Hcci,
    #HInner⟩
  isplitl []
  · iexact HDeadline
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    iapply HDone
    · itrivial
    inext
    iintro %ch %γch #Hch
    iapply HΦ
    iapply isContextDone_weaken $$ HP Hch
  isplitl []
  · iintro %cl
    imodintro
    iintro %Φ Hpre HΦ
    ihave #HErr' := HErr $$ %cl
    iapply HErr' $$ Hpre
    inext
    iintro %err Herr
    iapply HΦ
    cases cl
    case Done => iexact Herr
    all_goals
      dsimp only
      by_cases herr : err = interface.nil
      · simp only [herr, ↓reduceIte]; itrivial
      · simp only [herr, ↓reduceIte]
        icases Herr with ⟨#Hp, #Hc⟩
        isplitl []
        · imodintro; iapply HP $$ Hp
        · iexact Hc
  isplitl []
  · iexact HValue
  isplitl []
  · imodintro
    iintro %Φ #Hcl HΦ
    iapply HErrDone $$ Hcl
    inext
    iintro %err %ht #Hce #Hp
    iapply HΦ $$ %err %ht Hce
    imodintro; iapply HP $$ Hp
  isplitl []
  · imodintro
    iintro %ch #Hd
    iapply HDoneFresh $$ Hd
  icases HParentCC with ⟨%hstop, #HPar⟩
  isplitl []
  · isplitl []
    · ipureintro; exact hstop
    · imodintro
      iintro %ch %cch %Φ #Hd #Hcch %hne HΦ
      iapply HPar $$ %ch %cch Hd Hcch %hne
      inext
      iintro %p %γp %Pp #Hp #HPp
      iapply HΦ $$ %p %γp %Pp Hp
      imodintro
      iintro #Hq
      iapply HP
      iapply HPp $$ Hq
  isplitl []
  · iexact Hcci
  iapply innerCancelCtx_weaken c s { s with PDone := P' } rfl $$ HP HInner

/-- **A context's innermost `*cancelCtx`** (`"#HInner"`), for a client that walks the chain itself
(`wp_parentCancelCtx_inner`, `innerCancelCtx_valueCtx`). -/
theorem isContext_innerCancelCtx (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isContext c s ⊢ innerCancelCtx c s := by
  unfold isContext isContextDef
  iintro ⟨-, -, -, -, -, -, -, -, #HInner⟩
  iexact HInner

/-- The lock invariant's half of the done cell: `none` (own half) or `some ch` (discarded). -/
def doneFrag (γ : ContextNames) (od : Option GoChan) : IProp GF :=
  match od with
  | none => dghostVar γ.doneGn (.own (1 : Qp).half) (none : Option GoChan)
  | some ch => dghostVar γ.doneGn .discard (some ch)

/-- The lock invariant's half of the closed flag. -/
def closedFrag (γ : ContextNames) (closed : Bool) : IProp GF :=
  if closed then ContextClosed γ else dghostVar γ.closedGn (.own (1 : Qp).half) false

theorem isChan_ne_nil (ch : GoChan) (γ : ChanNames) :
    isChan (GF := GF) ch γ Unit ⊢ ⌜ch ≠ chan.nil⌝ := by
  rw [isChan_unseal]
  iintro H
  iNamed H
  ipureintro; exact Hnotnull

theorem backgroundCtx_ne_stopCtx : context.backgroundCtx.ty ≠ context.stopCtx.ty := by
  unfold context.backgroundCtx.ty context.stopCtx.ty
  intro h; injection h with h1; simp at h1

theorem ptrCancelCtx_ne_stopCtx :
    go.GoType.PointerType context.cancelCtx.ty ≠ context.stopCtx.ty := by
  unfold context.stopCtx.ty
  intro h; cases h

/-- `child` as a key of a `children` map (`canceler`) is safe (comparable). -/
instance safeMapKey_cancelCtx (c : Loc) :
    SafeMapKey (GF := GF) context.canceler.ty
      (interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c : GoInterface) :=
  safeMapKey_interface_pointer _ _ _

/-- A `*timerCtx` as a key of a `children` map is safe (comparable). -/
instance safeMapKey_timerCtx (c : Loc) :
    SafeMapKey (GF := GF) context.canceler.ty
      (interface.mkOk (go.GoType.PointerType context.timerCtx.ty) #c : GoInterface) :=
  safeMapKey_interface_pointer _ _ _

theorem todoCtx_ne_stopCtx : context.todoCtx.ty ≠ context.stopCtx.ty := by
  unfold context.todoCtx.ty context.stopCtx.ty
  intro h; injection h with h1; simp at h1

/-- **A context that is never done** (persistent): its `Done()` returns `nil`, and it is not a
`stopCtx`. `Background()` and `TODO()` (`nilDoneCtx_background`, `nilDoneCtx_todo`), and a chain of
`*valueCtx`s over one (`nilDoneCtx_valueCtx`: a `*valueCtx` promotes its parent's `Done`). Go's
`propagateCancel` returns at once for such a parent (`done == nil`), as `parentCancelCtx` does
(`false`), so `removeChild` (past its `stopCtx` assertion) does too: the parent's other methods are
never called. -/
def nilDoneCtx (parent : GoInterfaceOk) : IProp GF :=
  iprop(⌜parent.ty ≠ context.stopCtx.ty⌝ ∗
    □ (∀ Φ : val → IProp GF, ▷ Φ #chan.nil -∗
      WP (App (Val #(methods parent.ty go!"Done" parent.v)) (Val #())) {{ Φ }}))

instance nilDoneCtx_pers (parent : GoInterfaceOk) : Persistent (nilDoneCtx (GF := GF) parent) := by
  unfold nilDoneCtx; infer_instance

theorem cancelCtxLockInv_closed (c : Loc) (γ : ContextNames) (P R : IProp GF) (X : CtxErrs GF)
    (x : GoChan) (cause : GoError) (hcause : cause ≠ interface.nil) :
    ⊢ ContextClosed γ -∗ dghostVar γ.doneGn .discard (some x) -∗ X.cause cause -∗
      structFieldRef context.cancelCtx go!"children" c ↦ map.nil -∗
      structFieldRef context.cancelCtx go!"cause" c ↦ cause -∗ R -∗
      cancelCtxLockInv c γ P R X := by
  iintro #Hcl #Hd #Hcau Hch Hca HR
  unfold cancelCtxLockInv
  iexists map.nil, cause, some x, true
  simp only [causeInv, ↓reduceIte, named]
  iframe
  iframe #
  ipureintro; exact hcause

theorem isContextDone_doneGn (s : ContextDesc (IProp GF)) (ch : GoChan) (γch : ChanNames) :
    isContextDone s ch γch ⊢ dghostVar s.Done_gn.doneGn .discard (some ch) := by
  rw [isContextDone_unseal]; unfold isContextDoneDef
  iintro ⟨$, -⟩

/-- Once the Done channel `ch` of a `*cancelCtx` is determined, it is not `closedchan` or the
context is done (`doneFresh`, from the invariant). -/
theorem cancelCtx_doneFresh (c : Loc) (γ : ContextNames) (P : IProp GF) (X : CtxErrs GF)
    (ch : GoChan) :
    ⊢ isCancelCtxOfX c γ P X -∗ dghostVar γ.doneGn .discard (some ch) -∗ |={⊤}=>
      doneFreshT γ ch := by
  iintro #Hc #Hd
  iunfold isCancelCtxOfX at Hc
  icases Hc with ⟨%R, #Hc⟩
  iunfold isCancelCtxOfRX at Hc
  icases Hc with ⟨-, #Hinv, -⟩
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  ihave Hx : ▷ (cancelCtxInv c γ P X ∗ doneFreshT γ ch) $$ [Hi]
  · inext
    unfold cancelCtxInv
    icases Hi with ⟨%od, %e, Hdone, Hdg, Herr, Hcg⟩
    cases od with
    | none =>
      dsimp only
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Hd Hdg
      cases h
    | some ch' =>
      icases Hdg with ⟨%γch, #Hd', #Hfr⟩
      ihave #Hdd' := isContextDone_doneGn _ _ _ $$ Hd'
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Hd Hdd'
      cases h
      isplitl [Hdone Herr Hcg]
      · iexists (some ch), e; iframe; iexists γch; iframe #
      unfold doneFresh doneFreshT
      icases Hfr with (#Hf | ⟨-, #Hcl⟩)
      · ileft; iexact Hf
      · iright; iexact Hcl
  icases Hx with ⟨Hi, >#Hfr⟩
  imod Hclose $$ Hi with -
  imodintro
  iexact Hfr

/-- Once a `*cancelCtx` is done, its Done proposition holds (from the invariant). -/
theorem cancelCtx_closed_PDone (c : Loc) (γ : ContextNames) (P : IProp GF) (X : CtxErrs GF) :
    ⊢ isCancelCtxOfX c γ P X -∗ ContextClosed γ -∗ |={⊤}=> ▷ □ P := by
  iintro #Hc #Hcl
  iunfold isCancelCtxOfX at Hc
  icases Hc with ⟨%R, #Hc⟩
  iunfold isCancelCtxOfRX at Hc
  icases Hc with ⟨-, #Hinv, -⟩
  imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hinv with ⟨Hi, Hclose⟩
  ihave Hx : ▷ (cancelCtxInv c γ P X ∗ □ P) $$ [Hi]
  · inext
    unfold cancelCtxInv
    icases Hi with ⟨%od, %e, Hdone, Hdg, Herr, Hcg⟩
    by_cases he : e = interface.nil
    · subst he
      rw [ite_eq_left rfl] at *
      iunfold ContextClosed at Hcl
      ihave %h := dghostVar_agree _ _ _ _ _ $$ Hcl Hcg
      cases h
    · rw [ite_eq_right he] at *
      icases Hcg with ⟨%ht, #Hce, #Hp, #Hc'⟩
      isplitl
      · iexists od, e; iframe Hdone Hdg Herr
        simp only [he, ↓reduceIte, named]
        iframe #
        ipureintro; exact ht
      · imodintro; iexact Hp
  icases Hx with ⟨Hi, #Hp⟩
  imod Hclose $$ Hi with -
  imodintro
  inext
  imodintro
  iexact Hp

theorem ownMap_not_nil_dup (mref : Loc) (m : GMap GoInterface Unit) :
    (ownMap mref (DFrac.own 1) m : IProp GF) ⊢ ownMap mref (DFrac.own 1) m ∗ ⌜mref ≠ map.nil⌝ := by
  rw [ownMap_unseal]; unfold ownMapDef
  iintro H
  iNamed H
  icases heapPointsto_non_null_dup _ _ _ $$ Hown with ⟨Hown, %h⟩
  isplitl
  · iexists mv, ps
    simp only [named]
    iframe
    ipureintro; exact Hrepr
  · ipureintro; exact h

/-- A `childCancelSpec` that needs nothing of the parent's Done proposition holds for any. -/
theorem childCancelSpec_true (Q : IProp GF) (k : GoInterface) :
    childCancelSpec iprop(True) k ⊢ childCancelSpec Q k := by
  cases k with
  | nil => simp only [childCancelSpec]; iintro H; iexact H
  | ok ki =>
    simp only [childCancelSpec]
    iintro ⟨%hty, #H⟩
    isplitl []
    · ipureintro; exact hty
    imodintro
    iintro %err %cause %Φ %herr #Hce #- HΦ
    iapply H $$ %err %cause %Φ %herr Hce [] HΦ
    imodintro; itrivial

/-- `childCancelSpec` is antitone in the proposition its `cancel` needs (which it gets
persistently). -/
theorem childCancelSpec_mono (P Q : IProp GF) (k : GoInterface) :
    ⊢ □ (□ Q -∗ P) -∗ childCancelSpec P k -∗ childCancelSpec Q k := by
  cases k with
  | nil => simp only [childCancelSpec]; iintro - H; iexact H
  | ok ki =>
    simp only [childCancelSpec]
    iintro #HQP ⟨%hty, #H⟩
    isplitl []
    · ipureintro; exact hty
    imodintro
    iintro %err %cause %Φ %herr #Hce #Hq HΦ
    iapply H $$ %err %cause %Φ %herr Hce [] HΦ
    imodintro; iapply HQP $$ Hq

/-- A new `*cancelCtx` (all fields zero) with Done proposition `P`, extra lock resource `R` and
errors `X`: fresh ghost names `γ`, its invariant and the lock invariant of `c.mu`; the
`Context` field is left out, for `propagateCancel` to set. -/
theorem cancelCtx_allocX (c : Loc) (P R : IProp GF) (X : CtxErrs GF) :
    ⊢ isClosedchanInit -∗ c ↦ (zero_val context.cancelCtx) -∗ R -∗ |={⊤}=>
      ∃ γ : ContextNames, isCancelCtxOfRX c γ P R X ∗
        ctxField c ↦ (interface.nil : GoInterface) := by
  iintro #Hcci Hc HRes
  iStructNamedPrefix Hc "F"
  imod dghostVar_alloc (GF := GF) (none : Option GoChan) with ⟨%gd, Hgd⟩
  icases dghostVar_split _ _ (.own (1 : Qp).half) (.own (1 : Qp).half) $$ [Hgd] with ⟨Hgd1, Hgd2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hgd
  imod dghostVar_alloc (GF := GF) false with ⟨%gc, Hgc⟩
  icases dghostVar_split _ _ (.own (1 : Qp).half) (.own (1 : Qp).half) $$ [Hgc] with ⟨Hgc1, Hgc2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hgc
  imod inv_alloc cancelCtxN ⊤ (cancelCtxInv c ⟨gd, gc⟩ P X) $$ [Fdone Ferr Hgd1 Hgc1]
    with #Hinv
  · inext
    unfold cancelCtxInv
    iexists none, GoInterface.nil
    rw [ite_eq_left rfl]
    dsimp only [doneAny]
    iframe Hgd1 Hgc1
    isplitl [Fdone]
    · iapply (sync.atomic.ownValue_zero _ _).1; iexact Fdone
    · iapply (sync.atomic.ownValue_zero _ _).1; iexact Ferr
  ihave HL : cancelCtxLockInv c ⟨gd, gc⟩ P R X $$ [Fchildren Fcause Hgd2 Hgc2 HRes]
  · unfold cancelCtxLockInv
    iexists (zero_val context.cancelCtx).children', (zero_val context.cancelCtx).cause', none,
      false
    simp only [Bool.false_eq_true, ↓reduceIte, named]
    iframe
    isplitl []
    · simp only [causeInv, Bool.false_eq_true, ↓reduceIte]; ipureintro; rfl
    simp only [childrenInv]
    ileft; ipureintro; rfl
  imod sync.init_Mutex (cancelCtxLockInv c ⟨gd, gc⟩ P R X) ⊤ _ $$ Fmu HL with #Hmu
  iexists ⟨gd, gc⟩
  iframe FContext
  unfold isCancelCtxOfRX; iframe #

/-- `cancelCtx_allocX` for the context errors `A` allows. -/
theorem cancelCtx_allocA (c : Loc) (P R : IProp GF) (A : GoInterface → Prop) :
    ⊢ isClosedchanInit -∗ c ↦ (zero_val context.cancelCtx) -∗ R -∗ |={⊤}=>
      ∃ γ : ContextNames, isCancelCtxOfRA c γ P R A ∗
        ctxField c ↦ (interface.nil : GoInterface) :=
  cancelCtx_allocX c P R (CtxErrs.std A)

/-- `cancelCtx_allocA` for a `*cancelCtx` that may be cancelled with any context error. -/
theorem cancelCtx_alloc (c : Loc) (P R : IProp GF) :
    ⊢ isClosedchanInit -∗ c ↦ (zero_val context.cancelCtx) -∗ R -∗ |={⊤}=>
      ∃ γ : ContextNames, isCancelCtxOfR c γ P R ∗ ctxField c ↦ (interface.nil : GoInterface) :=
  cancelCtx_allocA c P R (fun _ => True)

/-- The spec of `parent.Deadline()`, returning the deadline `dl` (`deadlineTime`; `ok = false` if there is
none). -/
def deadlineSpec (parent : GoInterfaceOk) (dl : Option time.Time) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ t : time.Time, ⌜deadlineTime dl t⌝ -∗
          Φ (PairV #t #(match dl with | none => false | some _ => true))) -∗
      WP (App (Val #(methods parent.ty go!"Deadline" parent.v)) (Val #())) {{ Φ }}))

instance deadlineSpec_pers (parent : GoInterfaceOk) (dl : Option time.Time) :
    Persistent (deadlineSpec (GF := GF) parent dl) := by
  unfold deadlineSpec; infer_instance

theorem deadlineSpec_isContext (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isContext parent s ⊢ deadlineSpec parent s.Deadline := by
  unfold isContext isContextDef deadlineSpec
  iintro ⟨#HDeadline, -⟩
  iexact HDeadline

/-- The spec of a cancel function: given `□ P`, it cancels the context with ghost names `γ`. -/
def cancelSpec (cancel : GoFunc) (γ : ContextNames) (P : IProp GF) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, □ P -∗ ▷ (ContextClosed γ -∗ Φ #()) -∗
    WP (App (Val #cancel) (Val #())) {{ Φ }}))

instance cancelSpec_pers (cancel : GoFunc) (γ : ContextNames) (P : IProp GF) :
    Persistent (cancelSpec (GF := GF) cancel γ P) := by
  unfold cancelSpec; infer_instance

theorem cancelSpec_weaken (cancel : GoFunc) (γ : ContextNames) (P P' : IProp GF) :
    ⊢ □ (P' -∗ P) -∗ cancelSpec cancel γ P -∗ cancelSpec cancel γ P' := by
  unfold cancelSpec
  iintro #HP #Hc
  imodintro
  iintro %Φ #Hp' HΦ
  iapply Hc $$ [] HΦ
  imodintro; iapply HP $$ Hp'

/-- **`ctx`'s `Err()` returns `context.Canceled`'s value** (persistent): what a context cancelled
by its own cancel function, under a parent that is never done, answers from then on
(`wp_WithCancel_Background_canceled`). -/
def errIsCanceled (ctx : GoInterfaceOk) : IProp GF :=
  iprop(∃ e : GoInterface, globalAddr context.Canceled ↦□ e ∗
    □ (∀ Φ : val → IProp GF, ▷ Φ #e -∗
      WP (App (Val #(methods ctx.ty go!"Err" ctx.v)) (Val #())) {{ Φ }}))

instance errIsCanceled_pers (ctx : GoInterfaceOk) : Persistent (errIsCanceled (GF := GF) ctx) := by
  unfold errIsCanceled; infer_instance

/-- The cancel-function spec of `wp_WithCancel` without its `ContextClosed` postcondition (the
form used before it gave `ContextClosed`). -/
theorem cancel_spec_forget (cancel : GoFunc) (γ : ContextNames) (P : IProp GF) :
    (□ (∀ Φ : val → IProp GF, □ P -∗ ▷ (ContextClosed γ -∗ Φ #()) -∗
        WP (App (Val #cancel) (Val #())) {{ Φ }}) : IProp GF) ⊢
      □ (∀ Φ : val → IProp GF, □ P -∗ ▷ (True -∗ Φ #()) -∗
        WP (App (Val #cancel) (Val #())) {{ Φ }}) := by
  iintro #Hc
  imodintro
  iintro %Φ #Hp HΦ
  iapply Hc $$ Hp
  inext
  iintro -
  iapply HΦ $$ []
  itrivial

/-- The extra lock resource of a `*timerCtx` `c` (`cancelCtxLockInv`): its `timer`, which
`c.mu` protects: `nil`, or a timer made by `AfterFunc`. -/
def timerR (c : Loc) : IProp GF :=
  iprop(∃ tm : Loc, structFieldRef context.timerCtx go!"timer" c ↦ tm ∗
    (⌜tm = Loc.null⌝ ∨ time.isFuncTimer tm))

theorem timerCtx_ne_stopCtx :
    go.GoType.PointerType context.timerCtx.ty ≠ context.stopCtx.ty := by
  unfold context.stopCtx.ty
  intro h; cases h

/-! ### Contexts and parents with any errors

`isContext` fixes the errors of a context to `Canceled` and `DeadlineExceeded`. `isParentX` and
`isContextX` take them as a parameter `X`. `isParentX` is what a child needs of its parent; it leaves
out `Err()` before the context is done, and lets `Err()` borrow a resource `T` from its caller. -/

/-- `innerCancelCtx` for a `*cancelCtx` whose errors are among `X`'s: `value(x, &cancelCtxKey)` and
`x.Value(&cancelCtxKey)` return the `*cancelCtx` `pc`, with `s`'s ghost names, whose Done proposition
gives `s`'s. Persistent. -/
def innerCancelCtxX (X : CtxErrs GF) (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop(∃ (pc : Loc) (Pp : IProp GF) (Xp : CtxErrs GF),
    ctxValue x cancelCtxKeyAny (· = interface.mkOk (go.GoType.PointerType cancelCtx.ty) #pc) ∗
    isCancelCtxOfX pc s.Done_gn Pp Xp ∗ CtxErrs.sub Xp X ∗ □ (□ Pp -∗ s.PDone))

instance innerCancelCtxX_persistent (X : CtxErrs GF) (x : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : Persistent (innerCancelCtxX X x s) := by
  unfold innerCancelCtxX; infer_instance

/-- `c.Done()` returns the Done channel of `s` (persistent). -/
def doneSpec (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ (ch : GoChan) (γch : ChanNames), isContextDone s ch γch -∗ Φ #ch) -∗
      WP (App (Val #(methods c.ty go!"Done" c.v)) (Val #())) {{ Φ }}))

instance doneSpec_persistent (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    Persistent (doneSpec c s) := by
  unfold doneSpec; infer_instance

/-- **`c` may be the parent of a context**, described by `s`, with the errors `X` (persistent):
* `Deadline()` and `Done()` as `s` says;
* once `c` is done, `Err()` returns a typed error of `X`, given the resource `T`, which it returns
  (`T` is `True` for a context of this package; a context of another type may need something of its
  caller, e.g. to take a lock);
* `c` is not a `stopCtx`;
* `c`'s innermost `*cancelCtx` has `s`'s ghost names (so `c`'s Done channel is its) and errors among
  `X`'s. So `parentCancelCtx(c)` finds it, `Cause(c)` reads its cause, and a child of `c` is
  registered with it.
It says nothing of `Err()` before `c` is done. -/
def isParentX (X : CtxErrs GF) (T : IProp GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    IProp GF :=
  iprop("#HDeadline" ∷ deadlineSpec c s.Deadline ∗
    "#HDone" ∷ doneSpec c s ∗
    "#HErrDone" ∷ □ (∀ Φ : val → IProp GF, ContextClosed s.Done_gn -∗ T -∗
      ▷ (∀ err : GoInterface, ⌜isTypedErr err⌝ -∗ X.err err -∗ T -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
    "%Hstop" ∷ ⌜c.ty ≠ context.stopCtx.ty⌝ ∗
    "#HInner" ∷ innerCancelCtxX X c s)

instance isParentX_persistent (X : CtxErrs GF) (T : IProp GF) (c : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : Persistent (isParentX X T c s) := by
  unfold isParentX; infer_instance

/-- **`c` is a context described by `s` with the errors `X`** (persistent): a parent (`isParentX`)
whose `Err()` may be called at any time, with nothing: it returns `nil`, or a typed error of `X`, and
then `c` is done. `isContext` is the instance at `Canceled` and `DeadlineExceeded`
(`isContextX_isContext`, `isContext_isContextX_of`). -/
def isContextX (X : CtxErrs GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop("#HErr" ∷ □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ err : GoInterface, (if err = interface.nil then iprop(True)
          else iprop(⌜isTypedErr err⌝ ∗ X.err err ∗ □ s.PDone ∗ ContextClosed s.Done_gn)) -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}) ∗
    "#HPar" ∷ isParentX X iprop(True) c s)

instance isContextX_persistent (X : CtxErrs GF) (c : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : Persistent (isContextX X c s) := by
  unfold isContextX; infer_instance

/-- `c.Err()`, given `T`, returns `nil` or an error of `X` (persistent), whether or not `c` is done:
what `Cause(c)` needs of it (`wp_CauseX_of`). A context of another type may return its error before it
is done, which `isContextX` rules out. -/
def errSpecX (X : CtxErrs GF) (T : IProp GF) (c : GoInterfaceOk) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, T -∗
      ▷ (∀ err : GoInterface, (⌜err = interface.nil⌝ ∨ X.err err) -∗ T -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}))

instance errSpecX_persistent (X : CtxErrs GF) (T : IProp GF) (c : GoInterfaceOk) :
    Persistent (errSpecX X T c) := by
  unfold errSpecX; infer_instance

theorem isContextX_errSpecX (X : CtxErrs GF) (T : IProp GF) (c : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : isContextX X c s ⊢ errSpecX X T c := by
  unfold isContextX errSpecX
  iintro ⟨#HErr, -⟩
  imodintro
  iintro %Φ HT HΦ
  iapply HErr
  · itrivial
  inext
  iintro %err Herr
  iapply HΦ $$ [Herr] HT
  by_cases he : err = interface.nil
  · ileft; ipureintro; exact he
  · simp only [he, ↓reduceIte]
    icases Herr with ⟨-, #He, -⟩
    iright; iexact He

/-- `innerCancelCtxX` is monotone in the errors and in the Done proposition. -/
theorem innerCancelCtxX_mono (X Y : CtxErrs GF) (x : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (P' : IProp GF) :
    ⊢ CtxErrs.sub X Y -∗ □ (s.PDone -∗ P') -∗ innerCancelCtxX X x s -∗
      innerCancelCtxX Y x { s with PDone := P' } := by
  iintro #Hs #HP #Hi
  unfold innerCancelCtxX
  icases Hi with ⟨%pc, %Pp, %Xp, #Hv, #Hc, #Hsp, #Hw⟩
  iexists pc, Pp, Xp
  iframe #
  isplitl []
  · iapply CtxErrs.sub_trans $$ Hsp Hs
  imodintro
  iintro #Hp
  iapply HP
  iapply Hw $$ Hp

/-- `doneSpec` is monotone in the Done proposition. -/
theorem doneSpec_mono (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) (P' : IProp GF) :
    ⊢ □ (s.PDone -∗ P') -∗ doneSpec c s -∗ doneSpec c { s with PDone := P' } := by
  unfold doneSpec
  iintro #HP #HDone
  imodintro
  iintro %Φ - HΦ
  iapply HDone
  · itrivial
  inext
  iintro %ch %γch #Hch
  iapply HΦ
  iapply isContextDone_weaken $$ HP Hch

/-- `isParentX` is monotone in the errors and in the Done proposition. -/
theorem isParentX_mono (X Y : CtxErrs GF) (T : IProp GF) (c : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) (P' : IProp GF) :
    ⊢ CtxErrs.sub X Y -∗ □ (s.PDone -∗ P') -∗ isParentX X T c s -∗
      isParentX Y T c { s with PDone := P' } := by
  unfold isParentX
  iintro #Hs #HP ⟨#HDeadline, #HDone, #HErrDone, %Hstop, #HInner⟩
  isplitl []
  · iexact HDeadline
  isplitl []
  · iapply doneSpec_mono $$ HP HDone
  isplitl []
  · imodintro
    iintro %Φ #Hcl HT HΦ
    iapply HErrDone $$ Hcl HT
    inext
    iintro %err %ht #He HT
    iapply HΦ $$ %err %ht [] HT
    iapply CtxErrs.sub_err $$ Hs He
  isplitl []
  · ipureintro; exact Hstop
  iapply innerCancelCtxX_mono $$ Hs HP HInner

/-- `isContextX` is monotone in the errors and in the Done proposition. -/
theorem isContextX_mono (X Y : CtxErrs GF) (c : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) (P' : IProp GF) :
    ⊢ CtxErrs.sub X Y -∗ □ (s.PDone -∗ P') -∗ isContextX X c s -∗
      isContextX Y c { s with PDone := P' } := by
  unfold isContextX
  iintro #Hs #HP ⟨#HErr, #HPar⟩
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    iapply HErr
    · itrivial
    inext
    iintro %err Herr
    iapply HΦ
    by_cases he : err = interface.nil
    · simp only [he, ↓reduceIte]; itrivial
    · simp only [he, ↓reduceIte]
      icases Herr with ⟨%ht, #He, #Hp, #Hcl⟩
      isplitl []
      · ipureintro; exact ht
      isplitl []
      · iapply CtxErrs.sub_err $$ Hs He
      isplitl []
      · imodintro; iapply HP $$ Hp
      · iexact Hcl
  iapply isParentX_mono $$ Hs HP HPar

/-- A context is a parent, whatever its caller lends. -/
theorem isContextX_isParentX (X : CtxErrs GF) (T : IProp GF) (c : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : isContextX X c s ⊢ isParentX X T c s := by
  unfold isContextX isParentX
  iintro ⟨-, #HDeadline, #HDone, #HErrDone, %Hstop, #HInner⟩
  isplitl []; · iexact HDeadline
  isplitl []; · iexact HDone
  isplitl []
  · imodintro
    iintro %Φ #Hcl HT HΦ
    iapply HErrDone $$ Hcl []
    · itrivial
    inext
    iintro %err %ht #He -
    iapply HΦ $$ %err %ht He HT
  isplitl []; · ipureintro; exact Hstop
  iexact HInner

/-- `innerCancelCtx` is `innerCancelCtxX` at the context errors. -/
theorem innerCancelCtx_X (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    innerCancelCtx x s ⊢ innerCancelCtxX (CtxErrs.std (fun _ => True)) x s := by
  unfold innerCancelCtx innerCancelCtxX
  iintro ⟨%pc, %Pp, #Hv, #Hc, #Hw⟩
  iunfold isCancelCtxOf at Hc
  icases Hc with ⟨%Xp, #Hc, #Hs⟩
  iexists pc, Pp, Xp
  iframe #

/-- The other direction, for errors that are context errors. -/
theorem innerCancelCtxX_of (X : CtxErrs GF) (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    ⊢ CtxErrs.sub X (CtxErrs.std (fun _ => True)) -∗ innerCancelCtxX X x s -∗ innerCancelCtx x s := by
  unfold innerCancelCtx innerCancelCtxX
  iintro #Hs ⟨%pc, %Pp, %Xp, #Hv, #Hc, #Hsp, #Hw⟩
  iexists pc, Pp
  iframe #
  iapply isCancelCtxOfX_of $$ [] Hc
  iapply CtxErrs.sub_trans $$ Hsp Hs

/-- **A context (`isContext`) is an `isContextX` at the context errors.** -/
theorem isContextX_isContext (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isContext c s ⊢ isContextX (CtxErrs.std (fun _ => True)) c s := by
  unfold isContext isContextDef isContextX isParentX
  iintro ⟨#HDeadline, #HDone, #HErr, -, #HErrDone, -, ⟨%Hstop, -⟩, -, #HInner⟩
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    ihave #HErr' := HErr $$ %Broadcast.Unknown
    iapply HErr'
    · itrivial
    inext
    iintro %err H1 H2
    iapply HΦ
    by_cases he : err = interface.nil
    · simp only [he, ↓reduceIte]; itrivial
    · simp only [he, ↓reduceIte]
      icases H1 with ⟨#Hp, #Hcl⟩
      icases H2 with #Hce
      ihave %ht := isCtxErr_typed _ $$ Hce
      simp only [CtxErrs.std_err]
      iframe #
      ipureintro; exact ht
  isplitl []
  · unfold deadlineSpec; iexact HDeadline
  isplitl []
  · unfold doneSpec; iexact HDone
  isplitl []
  · imodintro
    iintro %Φ #Hcl - HΦ
    iapply HErrDone $$ Hcl
    inext
    iintro %err %ht #Hce -
    iapply HΦ $$ %err %ht [] []
    · simp only [CtxErrs.std_err]
      isplitl []
      · iexact Hce
      · ipureintro; trivial
    · itrivial
  isplitl []; · ipureintro; exact Hstop
  iapply innerCancelCtx_X $$ HInner

/-- Once a parent is done, its Done proposition holds. -/
theorem innerCancelCtxX_PDone (X : CtxErrs GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    ⊢ innerCancelCtxX X c s -∗ ContextClosed s.Done_gn -∗ |={⊤}=> ▷ □ s.PDone := by
  iintro #Hi #Hcl
  iunfold innerCancelCtxX at Hi
  icases Hi with ⟨%pc, %Pp, %Xp, -, #Hc, -, #Hw⟩
  imod cancelCtx_closed_PDone $$ Hc Hcl with #Hp
  imodintro
  inext
  imodintro
  iapply Hw $$ Hp

/-- The result of `Value(&cancelCtxKey)` of a parent of any type, with the errors `X` and the Done
proposition `P`: if it is a `*cancelCtx`, it is a valid one, whose errors are among `X`'s and whose Done
proposition gives `P`; anything else is allowed. Persistent. -/
def foundCancelCtxX (X : CtxErrs GF) (P : IProp GF) (v : GoInterface) : IProp GF :=
  match v with
  | interface.ok ii =>
    if ii.ty = go.GoType.PointerType context.cancelCtx.ty then
      iprop(∃ (p : Loc) (γp : ContextNames) (Pp : IProp GF) (Xp : CtxErrs GF),
        ⌜ii.v = #p⌝ ∗ isCancelCtxOfX p γp Pp Xp ∗ CtxErrs.sub Xp X ∗ □ (□ Pp -∗ P))
    else iprop(True)
  | interface.nil => iprop(True)

instance foundCancelCtxX_persistent (X : CtxErrs GF) (P : IProp GF) (v : GoInterface) :
    Persistent (foundCancelCtxX X P v) := by
  unfold foundCancelCtxX
  split
  · split <;> infer_instance
  · infer_instance

/-- `c.Err()`, once `c` (described by `s`) is done, returns a typed error of `X` (persistent). -/
def errDoneSpec (X : CtxErrs GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop(□ (∀ Φ : val → IProp GF, ContextClosed s.Done_gn -∗
      ▷ (∀ err : GoInterface, ⌜isTypedErr err⌝ -∗ X.err err -∗ Φ #err) -∗
      WP (App (Val #(methods c.ty go!"Err" c.v)) (Val #())) {{ Φ }}))

instance errDoneSpec_persistent (X : CtxErrs GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    Persistent (errDoneSpec X c s) := by
  unfold errDoneSpec; infer_instance

/-- **`c` may be the parent of a context, and its type is unknown** (persistent): a context of another
package, with a Done channel of its own. In place of `isParentX`'s innermost `*cancelCtx`, which `c`'s
Done channel belongs to, it has what Go's `propagateCancel` uses of any parent:
* `Deadline()` and `Done()` as `s` says, and once `c` is done, `Err()` returns a typed error of `X`. The
  goroutine `propagateCancel` starts calls them too, so they borrow nothing from the caller;
* `Value(&cancelCtxKey)` returns, and a `*cancelCtx` it returns is a valid one (`foundCancelCtxX`), of any
  Done channel: if it is `c`'s, the child is registered with it;
* `c`'s type is not `stopCtx` and has no `AfterFunc(func()) func() bool` method, with which Go would
  register the child instead of starting a goroutine (not covered);
* an error of `X` is also a cause of `X`: `Cause(c)` is `c.Err()` if `Value(&cancelCtxKey)` finds no
  cancelled `*cancelCtx`. -/
def isForeignParentX (X : CtxErrs GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) : IProp GF :=
  iprop("#HDeadline" ∷ deadlineSpec c s.Deadline ∗
    "#HDone" ∷ doneSpec c s ∗
    "#HErrDone" ∷ errDoneSpec X c s ∗
    "#HValue" ∷ □ (∀ Φ : val → IProp GF, True -∗
      ▷ (∀ v : GoInterface, foundCancelCtxX X s.PDone v -∗ Φ #v) -∗
      WP (App (Val #(methods c.ty go!"Value" c.v)) (Val #cancelCtxKeyAny)) {{ Φ }}) ∗
    "%Hty" ∷ ⌜c.ty ≠ context.stopCtx.ty ∧
      go.typeSetContains c.ty context.afterFuncer.ty = false⌝ ∗
    "#HErrCause" ∷ □ (∀ e : GoInterface, X.err e -∗ X.cause e))

instance isForeignParentX_persistent (X : CtxErrs GF) (c : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : Persistent (isForeignParentX X c s) := by
  unfold isForeignParentX; infer_instance

/-- `k.Done()` returns the Done channel of some context (persistent): what the goroutine
`propagateCancel` starts for a parent of unknown type (`isForeignParentX`) needs of the child `k`, to end
once `k` is done. -/
def childDoneSpec (k : GoInterface) : IProp GF :=
  match k with
  | interface.ok ki => iprop(∃ s : ContextDesc (IProp GF), doneSpec ki s)
  | interface.nil => iprop(False)

instance childDoneSpec_persistent (k : GoInterface) : Persistent (childDoneSpec (GF := GF) k) := by
  unfold childDoneSpec; split <;> infer_instance

/-- A parent context in the scope of these specs: a context that is never done (`nilDoneCtx`:
`Background()`, `TODO()`, a `*valueCtx` chain over one; Go's `parentCancelCtx` returns `false` on
their `nil` `Done()`, so `removeChild` and `propagateCancel` return at once for them), a parent
with some errors (`isParentX`), or one of unknown type (`isForeignParentX`). Introduced by `isParentCtx_background`, `isParentCtx_todo`
(`BackgroundCtx.lean`), `isParentCtx_nilDone`, `isParentCtx_ctx`, `isParentCtx_X`,
`isParentCtx_foreign`. -/
def isParentCtx (parent : GoInterfaceOk) : IProp GF :=
  iprop(nilDoneCtx parent ∨ (∃ (X : CtxErrs GF) (T : IProp GF) (s : ContextDesc (IProp GF)),
    isParentX X T parent s) ∨
    ∃ (X : CtxErrs GF) (s : ContextDesc (IProp GF)), isForeignParentX X parent s)

instance isParentCtx_pers (parent : GoInterfaceOk) : Persistent (isParentCtx (GF := GF) parent) := by
  unfold isParentCtx; infer_instance

theorem isParentCtx_nilDone (parent : GoInterfaceOk) :
    nilDoneCtx (GF := GF) parent ⊢ isParentCtx parent := by
  iintro #H
  unfold isParentCtx; ileft; iexact H

theorem isParentCtx_X (X : CtxErrs GF) (T : IProp GF) (parent : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : isParentX X T parent s ⊢ isParentCtx parent := by
  iintro #H
  unfold isParentCtx; iright; ileft; iexists X, T, s; iexact H

theorem isParentCtx_foreign (X : CtxErrs GF) (parent : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) : isForeignParentX X parent s ⊢ isParentCtx parent := by
  iintro #H
  unfold isParentCtx; iright; iright; iexists X, s; iexact H

theorem isParentCtx_ctx (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isContext (GF := GF) parent s ⊢ isParentCtx parent := by
  iintro #H
  iapply isParentCtx_X (CtxErrs.std (fun _ => True)) iprop(True) parent s
  iapply isContextX_isParentX
  iapply isContextX_isContext $$ H

end wps

end context

end Perennial
