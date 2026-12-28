/-
`WithDeadlineCause`, `WithDeadline` and `WithTimeout` of `context.Background()`.

`context.WithDeadlineCause.spec` takes an `isContext` parent, which `Background()`'s value is not
(its `Done()` is `nil`, its `Deadline()` returns no deadline). These are the counterparts of
`wp_WithCancel_Background` (`WithCancelGen.lean`) for the deadline constructors, for the common Go
idiom `ctx, cancel := context.WithTimeout(context.Background(), timeout)`: the new context is a
`*timerCtx` whose parent is `Background()`, so it has no values, the deadline given (`WithTimeout`:
`time.Now().Add(timeout)`, some time `d`) and the Done proposition `True`, and its `cancel`
function needs nothing. Only `isPkgInit` is required: `closedchan` is closed once `context` is
initialized (`isClosedchanInit_of_init`).

`wp_WithDeadlineCause_Background_of` is `wp_WithDeadlineCauseX_of` (`WithDeadlineX.lean`) for a parent
that is never done and has no deadline (`deadlineParent_nilDone`), at the context errors.

The post also gives the new context's innermost `*cancelCtx` (`innerCancelCtx`, its embedded one), so that a `*valueCtx` built on it is a context (`isContext_valueCtx`).
-/
module

public import Perennial.Spec.context.WithDeadlineCause
public import Perennial.Spec.context.WithDeadline
public import Perennial.Spec.context.WithTimeout
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.atomic.Value__Load
public import Perennial.Spec.time.Until
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.time.Time__Add
public import Perennial.Spec.time.Now
public import Perennial.Spec.context.cancelCtx__Done
public import Perennial.Spec.context.cancelCtx__Err
public import Perennial.Spec.context.cancelCtx__propagateCancel
public import Perennial.Spec.context.timerCtx__cancel
public import Perennial.Spec.context.cancelCtx__cancel
public import Perennial.Spec.time.Time__Before
public import Perennial.Proof.context.WithDeadlineX

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- The descriptor of a context made from `Background()` with the deadline `d`: no values, the
deadline `d`, Done names `γ'`, Done proposition `True`. -/
abbrev bgDeadlineDesc (d : time.Time) (γ' : ContextNames) : ContextDesc (IProp GF) :=
  { Values := ∅, Deadline := some d, Done_gn := γ', PDone := iprop(True) }

/-- `WithDeadlineCause(Background(), d, cause)` (see the file header). -/
theorem wp_WithDeadlineCause_Background_of
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_Before : time.Time.Before.spec (GF := GF) (hG := hG))
    (wp_Until : time.Until.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_timerCtx_cancel : context.timerCtx.cancel.spec (GF := GF) (hG := hG))
    (d : time.Time) (cause : GoError) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (App (Val (@! context.WithDeadlineCause)) (Val #(interface.ok backgroundCtxVal)))
        (Val #d)) (Val #cause))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom backgroundCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} := by
  iintro %Φ #Hpkg HΦ
  ihave #Hdl := deadlineSpec_background (GF := GF)
  ihave #Hnd := nilDoneCtx_background (GF := GF)
  ihave #Hpar := deadlineParent_nilDone (CtxErrs.std (fun _ => True)) iprop(True)
    (CtxErrs.std (fun _ => True)) _ $$ Hnd Hdl
  ihave #HYC := CtxErrs.stdAll_hasCanceled $$ Hpkg
  ihave #HYD := CtxErrs.stdAll_hasDeadline cause $$ Hpkg
  iapply wp_WithDeadlineCauseX_of wp_Lock wp_Unlock wp_VLoad wp_Before wp_Until wp_AfterFunc
    wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_cancel wp_propagateCancel wp_timerCtx_cancel
    _ _ iprop(True) ∅ backgroundCtxVal none d cause $$ [$Hpkg $Hpar $HYC $HYD]
  inext
  iintro %ctx' %c %γ' %cancel %d' ⟨%hd, #Hcancel, %hs, #Hf, -, #Hc, -⟩
  have hd : d' = d := hd.resolve_right (by simp)
  subst hd
  ihave #Hc' := isContext_isContextX_of wp_VLoad _ _ $$ [$Hpkg $Hc]
  iapply HΦ $$ %ctx' %γ' %cancel
  isplitl []
  · iexact Hcancel
  isplitl []
  · iexact Hc'
  isplitl []
  · iapply ctxValueFrom_deadline ctx' backgroundCtxVal c hs $$ Hf
  · iapply isContext_innerCancelCtx $$ Hc'

/-- `WithDeadline(Background(), d)`: `WithDeadlineCause(Background(), d, nil)`. -/
theorem wp_WithDeadline_Background_of
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_Before : time.Time.Before.spec (GF := GF) (hG := hG))
    (wp_Until : time.Until.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_timerCtx_cancel : context.timerCtx.cancel.spec (GF := GF) (hG := hG))
    (d : time.Time) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (Val (@! context.WithDeadline)) (Val #(interface.ok backgroundCtxVal))) (Val #d))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom backgroundCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} := by
  have wp_WDC := wp_WithDeadlineCause_Background_of wp_Lock wp_Unlock wp_VLoad wp_Before wp_Until
    wp_AfterFunc wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_cancel wp_propagateCancel
    wp_timerCtx_cancel
  wp_start
  wp_auto
  wp_apply (wp_WDC d _) as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx'⟩
  wp_end
  iframe #

/-- `WithTimeout(Background(), timeout)`: `WithDeadline(Background(), time.Now().Add(timeout))`,
some deadline `d`. -/
theorem wp_WithTimeout_Background_of
    (wp_TAdd : time.Time.Add.spec (GF := GF) (hG := hG))
    (wp_Now : time.Now.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_Before : time.Time.Before.spec (GF := GF) (hG := hG))
    (wp_Until : time.Until.spec (GF := GF) (hG := hG))
    (wp_AfterFunc : time.AfterFunc.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_timerCtx_cancel : context.timerCtx.cancel.spec (GF := GF) (hG := hG))
    (tmo : time.Duration) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context }}
      (App (App (Val (@! context.WithTimeout)) (Val #(interface.ok backgroundCtxVal)))
        (Val #tmo))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc) (d : time.Time),
        RET (PairV #(interface.ok ctx') #cancel);
        □ (∀ Φ : val → IProp GF, True -∗ ▷ (True -∗ Φ #()) -∗
          WP (App (Val #cancel) (Val #())) {{ Φ }}) ∗
        isContext ctx' (bgDeadlineDesc d γ') ∗ ctxValueFrom backgroundCtxVal ctx' ∗
          innerCancelCtx ctx' (bgDeadlineDesc d γ') }} := by
  have wp_WD := wp_WithDeadline_Background_of wp_Lock wp_Unlock wp_VLoad wp_Before wp_Until
    wp_AfterFunc wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_cancel wp_propagateCancel
    wp_timerCtx_cancel
  wp_start
  imod machineClockLb_min (L := hG.goose_localGS) with #Hclk
  wp_auto
  wp_apply (wp_Now _) $$ [$Hclk] as %now -
  wp_apply wp_TAdd as %d -
  wp_apply (wp_WD d) as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx'⟩
  wp_end
  iframe #

end proof

end context

end Perennial
