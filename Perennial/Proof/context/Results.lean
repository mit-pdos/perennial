/-
Results of `context` derived from the linked ones, under their old names: the methods of
`*cancelCtx` and `*timerCtx` (`wp_cancelCtx_Done`, ..., `wp_timerCtx_cancel`, the Link's
`cancelCtx.wp_Done`, ...), the promoted methods of `*timerCtx` (`wp_timerCtx_Done`, ...), the
three cases of `propagateCancel`'s spec (`wp_propagateCancel_nilDone`, `_background`, `_background_any`,
`_todo`, `_todo_any`, `_cancelCtx`, `_ctx`, `_any`), the other triples of `WithCancel` (`wp_WithCancel_gen`, `wp_WithCancel_genA`,
`wp_WithCancel_ctx`, `wp_WithCancel_any`, `wp_WithCancel_Background`,
`wp_WithCancel_Background_canceled`, `wp_WithCancel_TODO`, `wp_WithCancel_ctxBg`), of the deadline constructors (`wp_WithDeadlineCause_Background`,
`wp_WithDeadline_Background`, `wp_WithTimeout_Background`) and of `parentCancelCtx` (`wp_parentCancelCtx_self`,
`wp_parentCancelCtx_timer`, `wp_parentCancelCtx_inner`), the `atomic.Value` cells (`wp_done_Load`,
...) and the `isContext`s of `*cancelCtx`, `*timerCtx` and `*valueCtx` (`isContext_valueCtx`,
`isContext_valueCtx_notIntPtr`, and `WithValue`'s corollary `wp_WithValue_ctx`): each the shared
`_of` lemma applied to the linked results. The constructors and `Cause` for parents with any errors
(`isParentX`) are at the end: `wp_WithCancelX` (`wp_WithCancel_foreign`: a parent of unknown type), `wp_WithDeadlineCauseX`, `wp_WithDeadlineX`,
`wp_WithTimeoutX`, `wp_CauseX`, `wp_Cause_closed`.
-/
module

public import Perennial.Proof.context.Link
public import Perennial.Proof.context.CancelCtxCells
public import Perennial.Proof.context.CancelCtxContext
public import Perennial.Proof.context.TimerCtx
public import Perennial.Proof.context.PropagateCancel
public import Perennial.Proof.context.CauseX
public import Perennial.Proof.context.WithCancelX
public import Perennial.Proof.context.WithCancelGen
public import Perennial.Proof.context.WithDeadlineX
public import Perennial.Proof.context.WithDeadlineBackground
public import Perennial.Proof.context.ValueCtxContext

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-! ### Methods of `*cancelCtx` and `*timerCtx` whose errors are context errors -/

/-- `c.Done()` for a `*cancelCtx` whose errors are context errors (`cancelCtx.wp_Done`: any errors). -/
theorem wp_cancelCtx_Done (c : Loc) (γ : ContextNames) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P }}
      (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"Done" #c)) (Val #()))
    {{ (ch : GoChan) (γch : ChanNames), RET #ch; isContextDone (cdesc γ P) ch γch ∗
        doneFresh γ P ch }} :=
  wp_cancelCtx_Done_any_of cancelCtx.wp_Done c γ P

/-- `c.Err()` for a `*cancelCtx` with the context errors `A` allows (`isCancelCtxOfA`): `nil`, or
(always, given `ContextClosed γ`) a typed error that is `Canceled`'s or `DeadlineExceeded`'s value
(`isCtxErr`), one `A` allows, with `□ P` and `ContextClosed γ` (`cancelCtx.wp_Err`: any errors). -/
theorem wp_cancelCtx_Err (c : Loc) (γ : ContextNames) (P : IProp GF) (A : GoInterface → Prop)
    (cl : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P A ∗
        (if cl then ContextClosed γ else iprop(True)) }}
      (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"Err" #c)) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜cl = true → e ≠ interface.nil⌝ ∗
        (if e = interface.nil then iprop(True)
         else iprop(⌜isTypedErr e⌝ ∗ isCtxErr e ∗ □ P ∗ ContextClosed γ ∗ ⌜A e⌝)) }} :=
  wp_cancelCtx_ErrA_of cancelCtx.wp_Err c γ P A cl

/-- `cancelCtx.wp_Value` under its old name. -/
theorem wp_cancelCtx_Value : cancelCtx.Value.spec (GF := GF) (hG := hG) :=
  cancelCtx.wp_Value

/-- `c.cancel(rm, err, cause)` for a `*cancelCtx` with the context errors `A` allows, any cause
(`cancelCtx.wp_cancel`: any errors). -/
theorem wp_cancelCtx_cancel (c : Loc) (γ : ContextNames) (P : IProp GF) (A : GoInterface → Prop)
    (rm : Bool) (err cause : GoInterface) (herr : isTypedErr err) (hA : A err) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P A ∗ isCtxErr err ∗ □ P ∗
        (if rm then iprop(∃ parent : GoInterfaceOk,
            structFieldRef context.cancelCtx go!"Context" c ↦□ (interface.ok parent : GoInterface) ∗
            isParentCtx parent)
         else iprop(True)) }}
      (App (App (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"cancel" #c))
        (Val #rm)) (Val #err)) (Val #cause))
    {{ RET #(); ContextClosed γ }} :=
  wp_cancelCtx_cancelA_of cancelCtx.wp_cancel c γ P A rm err cause herr hA

/-- `c.cancel(rm, err, cause)` for a `*timerCtx` that any context error may cancel, any cause
(`timerCtx.wp_cancel`: any errors). -/
theorem wp_timerCtx_cancel (c : Loc) (γ : ContextNames) (rm : Bool) (err cause : GoInterface)
    (herr : isTypedErr err) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        isCancelCtxOfR (tcc c) γ iprop(True) (timerR c) ∗ isCtxErr err ∗
        (if rm then iprop(∃ parent : GoInterfaceOk,
            ctxField (tcc c) ↦□ (interface.ok parent : GoInterface) ∗ isParentCtx parent)
         else iprop(True)) }}
      (App (App (App (Val #(methods (go.GoType.PointerType context.timerCtx.ty) go!"cancel" #c))
        (Val #rm)) (Val #err)) (Val #cause))
    {{ RET #(); ContextClosed γ }} :=
  wp_timerCtx_cancel_any_of timerCtx.wp_cancel c γ rm err cause herr

/-- `c.done.Load()` without the lock: `nil`, or a determined Done channel. -/
theorem wp_done_Load (c : Loc) (γ : ContextNames) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P }}
      (App (Val (structFieldRef context.cancelCtx go!"done" c @!!
        go.GoType.PointerType sync.atomic.Value.ty @!! go!"Load")) (Val #()))
    {{ (od : Option GoChan), RET #(doneAny od);
        match od with
        | none => iprop(True)
        | some ch => ∃ γch, isContextDone (cdesc γ P) ch γch ∗ doneFresh γ P ch }} :=
  wp_done_Load_of sync.atomic.Value.wp_Load c γ P

/-- `c.done.Load()` given the lock invariant's half of the done cell, which determines the
result. -/
theorem wp_done_Load_frag (c : Loc) (γ : ContextNames) (P : IProp GF) (od : Option GoChan) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P ∗ doneFrag γ od }}
      (App (Val (structFieldRef context.cancelCtx go!"done" c @!!
        go.GoType.PointerType sync.atomic.Value.ty @!! go!"Load")) (Val #()))
    {{ RET #(doneAny od); doneFrag γ od ∗
        match od with
        | none => iprop(True)
        | some ch => ∃ γch, isContextDone (cdesc γ P) ch γch ∗ doneFresh γ P ch }} :=
  wp_done_Load_frag_of sync.atomic.Value.wp_Load c γ P od

/-- `c.err.Load()` without the lock; given `ContextClosed γ` (`cl`), the error is not `nil`. -/
theorem wp_err_Load (c : Loc) (γ : ContextNames) (P : IProp GF) (cl : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P ∗
        (if cl then ContextClosed γ else iprop(True)) }}
      (App (Val (structFieldRef context.cancelCtx go!"err" c @!!
        go.GoType.PointerType sync.atomic.Value.ty @!! go!"Load")) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜cl = true → e ≠ interface.nil⌝ ∗
        (if e = interface.nil then iprop(True)
         else iprop(⌜isTypedErr e⌝ ∗ isCtxErr e ∗ □ P ∗ ContextClosed γ)) }} :=
  wp_err_Load_of sync.atomic.Value.wp_Load c γ P cl

/-- `c.err.Load()` given the lock invariant's half of the closed flag, which determines whether
the result is `nil`. -/
theorem wp_err_Load_frag (c : Loc) (γ : ContextNames) (P : IProp GF) (closed : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P ∗ closedFrag γ closed }}
      (App (Val (structFieldRef context.cancelCtx go!"err" c @!!
        go.GoType.PointerType sync.atomic.Value.ty @!! go!"Load")) (Val #()))
    {{ (e : GoInterface), RET #e; closedFrag γ closed ∗
        ⌜closed = false → e = interface.nil⌝ ∗ ⌜closed = true → isTypedErr e⌝ ∗
        □ (⌜closed = true⌝ -∗ P) ∗ □ (⌜closed = true⌝ -∗ isCtxErr e) }} :=
  wp_err_Load_frag_of sync.atomic.Value.wp_Load c γ P closed

/-- `c.done.Load()` once the Done channel `ch` is known: it returns `ch`. -/
theorem wp_done_Load_known (c : Loc) (γ : ContextNames) (P : IProp GF) (ch : GoChan) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P ∗
        dghostVar γ.doneGn .discard (some ch) }}
      (App (Val (structFieldRef context.cancelCtx go!"done" c @!!
        go.GoType.PointerType sync.atomic.Value.ty @!! go!"Load")) (Val #()))
    {{ RET #(doneAny (some ch)); True }} :=
  wp_done_Load_known_of sync.atomic.Value.wp_Load c γ P ch

/-- `parentCancelCtx(p)` for a `*cancelCtx` `p` whose Done channel `ch` (once determined, e.g.
by an earlier `p.Done()`) is not `closedchan`: it returns `p`. -/
theorem wp_parentCancelCtx_self (p : Loc) (γ : ContextNames) (P : IProp GF) (ch cch : GoChan)
    (hcch : ch ≠ cch) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf p γ P ∗
        dghostVar γ.doneGn .discard (some ch) ∗ globalAddr context.closedchan ↦□ cch }}
      (App (Val (@! context.parentCancelCtx))
        (Val #(interface.ok (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #p))))
    {{ RET (PairV #p #true); True }} :=
  wp_parentCancelCtx_self_of cancelCtx.wp_Done cancelCtx.wp_Value sync.atomic.Value.wp_Load p γ P ch
    cch hcch

/-- The `childCancelSpec` of a `*cancelCtx` child whose Done proposition follows from the
parent's. -/
theorem childCancelSpec_cancelCtx (c : Loc) (γ : ContextNames) (P Q : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P (fun _ => True) ∗
        □ (Q -∗ P) ⊢
      childCancelSpec Q (interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) :=
  childCancelSpec_cancelCtx_of cancelCtx.wp_cancel c γ P Q

/-- A `*cancelCtx` `c` (names `γ`, Done proposition `P`) whose parent has the deadline
`s.Deadline` is a context described by `s`. -/
theorem isContext_cancelCtx (c : Loc) (γ : ContextNames) (P : IProp GF) (parent : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) (hγ : s.Done_gn = γ) (hP : s.PDone = P) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗ deadlineSpec parent s.Deadline ⊢
      isContext (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c) s :=
  isContext_cancelCtx_of cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value
    sync.atomic.Value.wp_Load c γ P parent s hγ hP

/-- `c.propagateCancel(Background(), c)`: the parent is never canceled (`Done()` is `nil`). -/
theorem wp_propagateCancel_background (c : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok backgroundCtxVal)))
        (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
    {{ RET #(); ctxField c ↦ (interface.ok backgroundCtxVal : GoInterface) }} :=
  wp_propagateCancel_background_of cancelCtx.wp_propagateCancel c

/-- `c.propagateCancel(parent, child)` for a parent that is never done (`nilDoneCtx`), any
`child`: it only sets `c`'s `Context` field. -/
theorem wp_propagateCancel_nilDone (c : Loc) (parent : GoInterfaceOk) (k : GoInterface)
    [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗ nilDoneCtx parent }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} :=
  wp_propagateCancel_nilDone_of cancelCtx.wp_propagateCancel c parent k

/-- `c.propagateCancel(TODO(), c)`: the parent is never canceled (`Done()` is `nil`). -/
theorem wp_propagateCancel_todo (c : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok todoCtxVal)))
        (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
    {{ RET #(); ctxField c ↦ (interface.ok todoCtxVal : GoInterface) }} :=
  wp_propagateCancel_todo_of cancelCtx.wp_propagateCancel c

/-- `c.propagateCancel(parent, c)` for a parent that is a `*cancelCtx` described by `s` whose
Done proposition implies `c`'s: either the parent is already done (then `c` is canceled at once),
or `c` is added to the parent's `children` (with its `childCancelSpec`). -/
theorem wp_propagateCancel_cancelCtx (c : Loc) (γ : ContextNames) (P : IProp GF)
    (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P (fun _ => True) ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗
        (isContext parent s ∗ isCancelCtxCtx parent s ∗ □ (s.PDone -∗ P)) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} := by
  iintro %Φ ⟨#Hpkg, #Hc, Hf, #Hctx, -, #HPP⟩ HΦ
  ihave #Hk := childCancelSpec_cancelCtx c γ P s.PDone $$ [$Hpkg $Hc $HPP]
  iapply wp_propagateCancel_ctx_of cancelCtx.wp_propagateCancel c parent s _ $$
    [$Hpkg $Hf $Hctx $Hk] HΦ

/-- `c.propagateCancel(parent, child)` for any context `parent` (`isContext`, described by `s`)
and a child whose `cancel(false, err, cause)` needs a typed error and `□ s.PDone`
(`childCancelSpec s.PDone`): the child is canceled at once if the parent is done, and is
otherwise added to the `children` of the `*cancelCtx` that `parentCancelCtx(parent)` finds, whose
Done proposition gives `s.PDone` (`"#HParentCC"`). -/
theorem wp_propagateCancel_ctx (c : Loc) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (k : GoInterface) [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗ isContext parent s ∗
        childCancelSpec s.PDone k }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} :=
  wp_propagateCancel_ctx_of cancelCtx.wp_propagateCancel c parent s k

/-- `c.propagateCancel(parent, child)` for any context `parent` (`isContext`) and a child whose
`cancel(false, err, cause)` needs nothing but a typed error (`childCancelSpec True`): the child
is canceled at once if the parent is done, and is otherwise added to the `children` of the
`*cancelCtx` that `parentCancelCtx(parent)` finds (`"#HParentCC"`; the branches for other
parents are not reached). -/
theorem wp_propagateCancel_any (c : Loc) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (k : GoInterface) [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) ∗ isContext parent s ∗
        childCancelSpec iprop(True) k }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok parent)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} :=
  wp_propagateCancel_any_of cancelCtx.wp_propagateCancel c parent s k

/-- `WithCancel(parent)`, given the spec of `c.propagateCancel(parent, c)` (see `wp_withCancel`):
the new `*cancelCtx` and its cancel function. -/
theorem wp_WithCancel_gen (parent : GoInterfaceOk) (P Pre : IProp GF)
    (Hprop : ∀ (c : Loc) (γ : ContextNames),
      {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P (fun _ => True) ∗
          ctxField c ↦ (interface.nil : GoInterface) ∗ Pre }}
        (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
          (Val #(interface.ok parent)))
          (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
      {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClosedchanInit ∗ Pre ∗
        isParentCtx parent }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) #cancel);
        cancelSpec cancel γ P ∗ isCancelCtxOf c γ P ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) }} :=
  wp_WithCancel_gen_of wp_withCancel cancelCtx.wp_cancel parent P Pre Hprop

/-- `WithCancel(parent)` for a new `*cancelCtx` with allowed errors `A` (which allow `Canceled`'s
value), given the spec of `c.propagateCancel(parent, c)`: `wp_WithCancel_genA_of` applied to the
linked results. -/
theorem wp_WithCancel_genA (parent : GoInterfaceOk) (P Pre : IProp GF) (A : GoInterface → Prop)
    (Hprop : ∀ (c : Loc) (γ : ContextNames),
      {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P A ∗
          ctxField c ↦ (interface.nil : GoInterface) ∗ Pre }}
        (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
          (Val #(interface.ok parent)))
          (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
      {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClosedchanInit ∗ Pre ∗
        isParentCtx parent ∗
        □ (∀ e : GoInterface, globalAddr context.Canceled ↦□ e -∗ ⌜A e⌝) }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) #cancel);
        cancelSpec cancel γ P ∗ isCancelCtxOfA c γ P A ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) }} :=
  wp_WithCancel_genA_of wp_withCancel cancelCtx.wp_cancel parent P Pre A Hprop

/-- `WithCancel(parent)` for any context `parent` (`isContext`, described by `s`) and any
proposition `PDone'`: the new context is a `*cancelCtx` with the parent's deadline, whose Done
proposition is `s.PDone ∨ PDone'` (it is done because its parent is, or because its cancel function
ran, which needs `□ PDone'`). -/
theorem wp_WithCancel_ctx (parent : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (PDone' : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext parent s }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        cancelSpec cancel γ' PDone' ∗
        isContext ctx' { s with PDone := iprop(s.PDone ∨ PDone'), Done_gn := γ' } ∗
        isCancelCtxCtx ctx' { s with PDone := iprop(s.PDone ∨ PDone'), Done_gn := γ' } ∗
        ctxValueFrom parent ctx' }} :=
  wp_WithCancel_ctx_of wp_withCancel cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value sync.atomic.Value.wp_Load parent s PDone'

/-- `WithCancel(parent)` for any context `parent` (`isContext`): the new context is a
`*cancelCtx` with the parent's deadline whose cancel function needs nothing (so its Done
proposition is `True`). -/
theorem wp_WithCancel_any (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext parent s }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        cancelSpec cancel γ' iprop(True) ∗
        isContext ctx' { s with PDone := iprop(True), Done_gn := γ' } ∗
        ctxValueFrom parent ctx' }} :=
  wp_WithCancel_any_of wp_withCancel cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value sync.atomic.Value.wp_Load parent s

/-- `WithCancel(Background())`: as `wp_WithCancel`, for a parent that is never done, with no
values and no deadline (so the new context's `PDone` is just `PDone'`, which the cancel function
needs). -/
theorem wp_WithCancel_Background (PDone' : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClosedchanInit }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok backgroundCtxVal)))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, □ PDone' -∗ ▷ (ContextClosed γ' -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := PDone' } ∗
        isCancelCtxCtx ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := PDone' } ∗
        ctxValueFrom backgroundCtxVal ctx' }} :=
  wp_WithCancel_Background_of wp_withCancel cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value sync.atomic.Value.wp_Load PDone'

/-- **`WithCancel(Background())`, whose cancel function makes `Err()` return `Canceled`'s value**
(`errIsCanceled`): `wp_WithCancel_Background_canceled_of` applied to the linked results (see
there). -/
theorem wp_WithCancel_Background_canceled :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok backgroundCtxVal)))
    {{ (c : Loc) (γ : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) #cancel);
        □ (∀ Φ : val → IProp GF,
            ▷ (ContextClosed γ -∗
                errIsCanceled (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c) -∗
                Φ #()) -∗
            WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c)
          { Values := ∅, Deadline := none, Done_gn := γ, PDone := iprop(True) } ∗
        isCancelCtxCtx (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c)
          { Values := ∅, Deadline := none, Done_gn := γ, PDone := iprop(True) } ∗
        ctxField c ↦□ (interface.ok backgroundCtxVal : GoInterface) }} :=
  wp_WithCancel_Background_canceled_of wp_withCancel cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value sync.atomic.Value.wp_Load

/-- `WithCancel(TODO())`: as `wp_WithCancel_Background` (`TODO()` is never done, and has no values
and no deadline). -/
theorem wp_WithCancel_TODO (PDone' : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClosedchanInit }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok todoCtxVal)))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, □ PDone' -∗ ▷ (ContextClosed γ' -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := PDone' } ∗
        isCancelCtxCtx ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := PDone' } ∗
        ctxValueFrom todoCtxVal ctx' }} :=
  wp_WithCancel_TODO_of wp_withCancel cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value sync.atomic.Value.wp_Load PDone'

/-- **`WithCancel(parent)` for a parent that is never done and has no deadline** (`ctxBg`:
`Background()`, `TODO()`, or a chain of `*valueCtx`s over one): `wp_WithCancel_ctxBg_of` applied to
the linked results (see there). -/
theorem wp_WithCancel_ctxBg (parent : GoInterfaceOk) (PDone' : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ ctxBg parent }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        cancelSpec cancel γ' PDone' ∗
        isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := PDone' } ∗
        isCancelCtxCtx ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := PDone' } ∗
        ctxValueFrom parent ctx' }} :=
  wp_WithCancel_ctxBg_of wp_withCancel cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value sync.atomic.Value.wp_Load parent PDone'

/-- `wp_timerCtx_Done_of` applied to the linked results (see there). -/
theorem wp_timerCtx_Done (c : Loc) (γ : ContextNames) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf (tcc c) γ P }}
      (App (Val #(methods (go.GoType.PointerType context.timerCtx.ty) go!"Done" #c)) (Val #()))
    {{ (ch : GoChan) (γch : ChanNames), RET #ch; isContextDone (cdesc γ P) ch γch ∗
        doneFresh γ P ch }} :=
  wp_timerCtx_Done_of cancelCtx.wp_Done c γ P

/-- `wp_timerCtx_Err_of` applied to the linked results (see there). -/
theorem wp_timerCtx_Err (c : Loc) (γ : ContextNames) (P : IProp GF) (cl : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf (tcc c) γ P ∗
        (if cl then ContextClosed γ else iprop(True)) }}
      (App (Val #(methods (go.GoType.PointerType context.timerCtx.ty) go!"Err" #c)) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜cl = true → e ≠ interface.nil⌝ ∗
        (if e = interface.nil then iprop(True)
         else iprop(⌜isTypedErr e⌝ ∗ isCtxErr e ∗ □ P ∗ ContextClosed γ)) }} :=
  wp_timerCtx_Err_of cancelCtx.wp_Err c γ P cl

/-- `wp_timerCtx_Value_of` applied to the linked results (see there). -/
theorem wp_timerCtx_Value (c : Loc) (γ : ContextNames) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf (tcc c) γ P }}
      (App (Val #(methods (go.GoType.PointerType context.timerCtx.ty) go!"Value" #c))
        (Val #cancelCtxKeyAny))
    {{ RET #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #(tcc c)); True }} :=
  wp_timerCtx_Value_of cancelCtx.wp_Value c γ P

/-- The `childCancelSpec` of a `*timerCtx` (it needs nothing of its parent's Done
proposition). -/
theorem childCancelSpec_timerCtx (c : Loc) (γ : ContextNames) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
        isCancelCtxOfR (tcc c) γ iprop(True) (timerR c) ⊢
      childCancelSpec iprop(True)
        (interface.mkOk (go.GoType.PointerType context.timerCtx.ty) #c) :=
  childCancelSpec_timerCtx_of timerCtx.wp_cancel c γ

/-- `parentCancelCtx(c)` for a `*timerCtx` `c` whose Done channel `ch` is not `closedchan`: it
returns the embedded `*cancelCtx`. -/
theorem wp_parentCancelCtx_timer (c : Loc) (γ : ContextNames) (P : IProp GF) (ch cch : GoChan)
    (hcch : ch ≠ cch) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf (tcc c) γ P ∗
        dghostVar γ.doneGn .discard (some ch) ∗ globalAddr context.closedchan ↦□ cch }}
      (App (Val (@! context.parentCancelCtx))
        (Val #(interface.ok (interface.mk (go.GoType.PointerType context.timerCtx.ty) #c))))
    {{ RET (PairV #(tcc c) #true); True }} :=
  wp_parentCancelCtx_timer_of cancelCtx.wp_Done cancelCtx.wp_Value sync.atomic.Value.wp_Load c γ P
    ch cch hcch

/-- A `*timerCtx` `c` (names `γ`, Done proposition `True`) with deadline `d` is a context
described by `s` (whose deadline is `some d`). -/
theorem isContext_timerCtx (c : Loc) (γ : ContextNames) (d : time.Time)
    (s : ContextDesc (IProp GF)) (hγ : s.Done_gn = γ) (hP : s.PDone = iprop(True))
    (hd : s.Deadline = some d) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
        isCancelCtxOfR (tcc c) γ iprop(True) (timerR c) ∗
        structFieldRef context.timerCtx go!"deadline" c ↦□ d ⊢
      isContext (interface.mk (go.GoType.PointerType context.timerCtx.ty) #c) s :=
  isContext_timerCtx_of cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_Value
    sync.atomic.Value.wp_Load c γ d s hγ hP hd


/-- `wp_propagateCancel_background_any_of` applied to the linked results (see there). -/
theorem wp_propagateCancel_background_any (c : Loc) (k : GoInterface)
    [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok backgroundCtxVal)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok backgroundCtxVal : GoInterface) }} :=
  wp_propagateCancel_background_any_of cancelCtx.wp_propagateCancel c k

/-- `wp_propagateCancel_todo_any_of` applied to the linked results (see there). -/
theorem wp_propagateCancel_todo_any (c : Loc) (k : GoInterface)
    [SafeMapKey (GF := GF) context.canceler.ty k] :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
        ctxField c ↦ (interface.nil : GoInterface) }}
      (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
        (Val #(interface.ok todoCtxVal)))
        (Val #k))
    {{ RET #(); ctxField c ↦ (interface.ok todoCtxVal : GoInterface) }} :=
  wp_propagateCancel_todo_any_of cancelCtx.wp_propagateCancel c k

/-- `WithDeadlineCause(Background(), d, cause)` (`wp_WithDeadlineCause_Background_of` applied to
the linked results): a context with no values, the deadline `d` and the Done proposition `True`,
whose `cancel` needs nothing, and whose innermost `*cancelCtx` is known (`innerCancelCtx`: a
`*valueCtx` on it is a context, `wp_WithValue_ctx`). -/
theorem wp_WithDeadlineCause_Background [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : time.Time) (cause : GoError) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (App (Val (@! context.WithDeadlineCause)) (Val #(interface.ok backgroundCtxVal)))
        (Val #d)) (Val #cause))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom backgroundCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} :=
  wp_WithDeadlineCause_Background_of sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.Value.wp_Load time.Time.wp_Before time.wp_Until time.wp_AfterFunc
    cancelCtx.wp_Done cancelCtx.wp_Err
    cancelCtx.wp_cancel cancelCtx.wp_propagateCancel timerCtx.wp_cancel d cause

/-- `WithDeadline(Background(), d)` (see `wp_WithDeadlineCause_Background`). -/
theorem wp_WithDeadline_Background [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (d : time.Time) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (Val (@! context.WithDeadline)) (Val #(interface.ok backgroundCtxVal))) (Val #d))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom backgroundCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} :=
  wp_WithDeadline_Background_of sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.Value.wp_Load time.Time.wp_Before time.wp_Until time.wp_AfterFunc
    cancelCtx.wp_Done cancelCtx.wp_Err
    cancelCtx.wp_cancel cancelCtx.wp_propagateCancel timerCtx.wp_cancel d

/-- `WithTimeout(Background(), tmo)` (see `wp_WithDeadlineCause_Background`): the deadline is
`time.Now().Add(tmo)`, some time `d`. -/
theorem wp_WithTimeout_Background [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (tmo : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (Val (@! context.WithTimeout)) (Val #(interface.ok backgroundCtxVal)))
        (Val #tmo))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc) (d : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom backgroundCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} :=
  wp_WithTimeout_Background_of time.Time.wp_Add time.wp_Now sync.Mutex.wp_Lock
    sync.Mutex.wp_Unlock sync.atomic.Value.wp_Load time.Time.wp_Before time.wp_Until time.wp_AfterFunc
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    timerCtx.wp_cancel tmo

/-- `wp_parentCancelCtx_inner_of` applied to the linked results: `parentCancelCtx(x)` returns
`x`'s innermost `*cancelCtx` (`innerCancelCtx`), once `x`'s Done channel is known and is not
`closedchan`. -/
theorem wp_parentCancelCtx_inner (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) (ch cch : GoChan)
    (hcch : ch ≠ cch) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      □ (∀ Φ : val → IProp GF, True -∗
        ▷ (∀ (ch : GoChan) (γch : ChanNames), isContextDone s ch γch -∗ Φ #ch) -∗
        WP (App (Val #(methods x.ty go!"Done" x.v)) (Val #())) {{ Φ }}) ∗
      innerCancelCtx x s ∗
      dghostVar s.Done_gn.doneGn .discard (some ch) ∗ globalAddr context.closedchan ↦□ cch ⊢
      ▷ (∀ (p : Loc) (γp : ContextNames) (Pp : IProp GF),
          isCancelCtxOf p γp Pp -∗ □ (□ Pp -∗ s.PDone) -∗ Φ (PairV #p #true)) -∗
      WP (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok x))) {{ Φ }} :=
  wp_parentCancelCtx_inner_of sync.atomic.Value.wp_Load x s ch cch hcch Φ

/-- **A `*valueCtx` over a context is a context** (`isContext_valueCtx_of` applied to the linked
results): over any parent `p` that is a context, with a key that is not `&cancelCtxKey` and compares
with it without panicking, it has `p`'s descriptor (and innermost `*cancelCtx`,
`isContext_innerCancelCtx`). -/
theorem isContext_valueCtx (q : Loc) (p : GoInterfaceOk) (key v : GoInterface)
    (s : ContextDesc (IProp GF)) (hk : key ≠ cancelCtxKeyAny) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext p s ∗
      vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗
      keyEqOk (GF := GF) cancelCtxKeyAny key ⊢
      isContext (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s :=
  isContext_valueCtx_of sync.atomic.Value.wp_Load q p key v s hk

/-- `isContext_valueCtx` for a key that is no `*int` (`notIntPtrKey`). -/
theorem isContext_valueCtx_notIntPtr (q : Loc) (p : GoInterfaceOk) (key v : GoInterface)
    (s : ContextDesc (IProp GF)) (hk : notIntPtrKey key) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext p s ∗
      vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ⊢
      isContext (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s :=
  isContext_valueCtx_notIntPtr_of sync.atomic.Value.wp_Load q p key v s hk

/-- **`WithValue(parent, key, v)` over a context** (`context.wp_WithValue` and
`isContext_valueCtx_notIntPtr`): for a key that is no `*int`, the new `*valueCtx` is a context with
the parent's descriptor, and its fields are `WithValue`'s. -/
theorem wp_WithValue_ctx [HasExt reflectExt] (parent key : GoInterfaceOk) (v : GoInterface)
    (n : Nat) (hc : reflect.comparableN n key.ty = some true)
    (hk : notIntPtrKey (GoInterface.ok key)) (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext parent s }}
      (App (App (App (Val (@! context.WithValue)) (Val #(GoInterface.ok parent)))
        (Val #(GoInterface.ok key))) (Val #v))
    {{ (q : Loc), RET #(interface.mkOk (go.GoType.PointerType context.valueCtx.ty) #q);
        isContext (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s ∗
        vctxField q ↦□ (GoInterface.ok parent) ∗
        structFieldRef context.valueCtx go!"key" q ↦□ (GoInterface.ok key) ∗
        structFieldRef context.valueCtx go!"val" q ↦□ v }} := by
  iintro %Φ ⟨#Hpkg, #Hctx⟩ HΦ
  wp_apply context.wp_WithValue parent key v n hc $$ [$Hpkg] as %q ⟨#Hf, #Hk, #Hv⟩
  ihave #Hq := isContext_valueCtx_notIntPtr q parent (GoInterface.ok key) v s hk $$
    [$Hpkg $Hctx $Hf $Hk $Hv]
  iapply HΦ
  iframe #

/-! ### The constructors and `Cause` for parents with any errors (`isParentX`) -/

/-- **`Cause(ctx)` at any time**, for a context whose `Err()` returns `nil` or an error of `X`
(`wp_CauseX_of` applied to the linked results; see there). -/
theorem wp_CauseX (X : CtxErrs GF) (T : IProp GF) (ctx : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ errSpecX X T ctx ∗ innerCancelCtxX X ctx s ∗ T }}
      (App (Val (@! context.Cause)) (Val #(interface.ok ctx)))
    {{ (e : GoInterface), RET #e; (⌜e = interface.nil⌝ ∨ X.err e ∨ X.cause e) ∗ T }} :=
  wp_CauseX_of sync.Mutex.wp_Lock sync.Mutex.wp_Unlock X T ctx s

/-- **`Cause(ctx)` once `ctx` is done**: one of `X`'s causes (`wp_Cause_closed_of`). -/
theorem wp_Cause_closed (X : CtxErrs GF) (T : IProp GF) (ctx : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isParentX X T ctx s ∗
        ContextClosed s.Done_gn ∗ T }}
      (App (Val (@! context.Cause)) (Val #(interface.ok ctx)))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ ∗ X.cause e ∗ T }} :=
  wp_Cause_closed_of sync.Mutex.wp_Lock sync.Mutex.wp_Unlock X T ctx s

/-- **`WithCancel(parent)` for a parent with the errors `X`** (`isParentX`, whose `Err()` borrows `T`
from the caller; `isContextX_isParentX` for a context), any proposition `PDone'` and errors `Y` for the
new context, which have the parent's and `Canceled`: the new context is a `*cancelCtx` with the
parent's deadline and the errors `Y`, whose Done proposition is `s.PDone ∨ PDone'` (it is done because
its parent is, or because its cancel function ran, which needs `□ PDone'`). -/
theorem wp_WithCancelX
    (X Y : CtxErrs GF) (T : IProp GF) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (PDone' : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isParentX X T parent s ∗ CtxErrs.sub X Y ∗
        CtxErrs.hasCanceled Y ∗ T }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) #cancel);
        cancelSpec cancel γ' PDone' ∗ isCancelCtxOfX c γ' iprop(s.PDone ∨ PDone') Y ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗
        isContextX Y (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c)
          { s with PDone := iprop(s.PDone ∨ PDone'), Done_gn := γ' } ∗ T }} :=
  wp_WithCancelX_of cancelCtx.wp_cancel cancelCtx.wp_propagateCancel cancelCtx.wp_Done
    cancelCtx.wp_Err X Y T parent s PDone'

/-- **`WithCancel(parent)` for a parent of unknown type with the errors `X`** (`isForeignParentX`), any
proposition `PDone'` and errors `Y` for the new context, which have the parent's and `Canceled`: the
same new context as `wp_WithCancelX`'s. -/
theorem wp_WithCancel_foreign
    (X Y : CtxErrs GF) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) (PDone' : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isForeignParentX X parent s ∗ CtxErrs.sub X Y ∗
        CtxErrs.hasCanceled Y }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) #cancel);
        cancelSpec cancel γ' PDone' ∗ isCancelCtxOfX c γ' iprop(s.PDone ∨ PDone') Y ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗
        isContextX Y (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c)
          { s with PDone := iprop(s.PDone ∨ PDone'), Done_gn := γ' } }} :=
  wp_WithCancel_foreign_of cancelCtx.wp_cancel cancelCtx.wp_propagateCancel cancelCtx.wp_Done
    cancelCtx.wp_Err X Y parent s PDone'

/-- **`WithDeadlineCause(parent, d, cause)`** for a parent with any errors or one that is never done
(`deadlineParent`), and errors `Y` for the new context, which have the parent's, `Canceled`, and what
the timer stores: `DeadlineExceeded`, with `cause` (or `DeadlineExceeded` if it is `nil`). The new
context's deadline is `d`, or the parent's if that is earlier; it has fresh ghost names, the errors `Y`
and the Done proposition `True` (its cancel function needs nothing). -/
theorem wp_WithDeadlineCauseX [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (X Y : CtxErrs GF) (T : IProp GF) (vs : GMap GoInterface GoInterface) (parent : GoInterfaceOk)
    (dl : Option time.Time) (d : time.Time) (cause : GoError) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ deadlineParent X T Y parent dl ∗
        CtxErrs.hasCanceled Y ∗ CtxErrs.hasDeadline Y cause ∗ T }}
      (App (App (App (Val (@! context.WithDeadlineCause)) (Val #(interface.ok parent))) (Val #d))
        (Val #cause))
    {{ (ctx' : GoInterfaceOk) (c : Loc) (γ' : ContextNames) (cancel : GoFunc) (d' : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        ⌜d' = d ∨ dl = some d'⌝ ∗
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        ⌜isDeadlineCtx ctx' c⌝ ∗ ctxField c ↦□ (interface.ok parent : GoInterface) ∗
        (∃ P : IProp GF, isCancelCtxOfX c γ' P Y) ∗
        isContextX Y ctx'
          { Values := vs, Deadline := some d', Done_gn := γ', PDone := iprop(True) } ∗
        T }} :=
  wp_WithDeadlineCauseX_of sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.Value.wp_Load time.Time.wp_Before time.wp_Until time.wp_AfterFunc
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    timerCtx.wp_cancel X Y T vs parent dl d cause

/-- **`WithDeadline(parent, d)`** (see `wp_WithDeadlineCauseX_of`): `WithDeadlineCause(parent, d, nil)`. -/
theorem wp_WithDeadlineX [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (X Y : CtxErrs GF) (T : IProp GF) (vs : GMap GoInterface GoInterface) (parent : GoInterfaceOk)
    (dl : Option time.Time) (d : time.Time) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ deadlineParent X T Y parent dl ∗
        CtxErrs.hasCanceled Y ∗ CtxErrs.hasDeadline Y interface.nil ∗ T }}
      (App (App (Val (@! context.WithDeadline)) (Val #(interface.ok parent))) (Val #d))
    {{ (ctx' : GoInterfaceOk) (c : Loc) (γ' : ContextNames) (cancel : GoFunc) (d' : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        ⌜d' = d ∨ dl = some d'⌝ ∗
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        ⌜isDeadlineCtx ctx' c⌝ ∗ ctxField c ↦□ (interface.ok parent : GoInterface) ∗
        (∃ P : IProp GF, isCancelCtxOfX c γ' P Y) ∗
        isContextX Y ctx'
          { Values := vs, Deadline := some d', Done_gn := γ', PDone := iprop(True) } ∗
        T }} :=
  wp_WithDeadlineX_of sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.Value.wp_Load time.Time.wp_Before time.wp_Until time.wp_AfterFunc
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    timerCtx.wp_cancel X Y T vs parent dl d

/-- **`WithTimeout(parent, timeout)`** (see `wp_WithDeadlineCauseX_of`):
`WithDeadline(parent, time.Now().Add(timeout))`, some deadline `d'`. -/
theorem wp_WithTimeoutX [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (X Y : CtxErrs GF) (T : IProp GF) (vs : GMap GoInterface GoInterface) (parent : GoInterfaceOk)
    (dl : Option time.Time) (timeout : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ deadlineParent X T Y parent dl ∗
        CtxErrs.hasCanceled Y ∗ CtxErrs.hasDeadline Y interface.nil ∗ T }}
      (App (App (Val (@! context.WithTimeout)) (Val #(interface.ok parent))) (Val #(timeout)))
    {{ (ctx' : GoInterfaceOk) (c : Loc) (γ' : ContextNames) (cancel : GoFunc) (d' : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        ⌜isDeadlineCtx ctx' c⌝ ∗ ctxField c ↦□ (interface.ok parent : GoInterface) ∗
        (∃ P : IProp GF, isCancelCtxOfX c γ' P Y) ∗
        isContextX Y ctx'
          { Values := vs, Deadline := some d', Done_gn := γ', PDone := iprop(True) } ∗
        T }} :=
  wp_WithTimeoutX_of time.Time.wp_Add time.wp_Now sync.Mutex.wp_Lock sync.Mutex.wp_Unlock
    sync.atomic.Value.wp_Load time.Time.wp_Before time.wp_Until time.wp_AfterFunc
    cancelCtx.wp_Done cancelCtx.wp_Err cancelCtx.wp_cancel cancelCtx.wp_propagateCancel
    timerCtx.wp_cancel X Y T vs parent dl timeout

end results

end context

end Perennial
