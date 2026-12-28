/-
The proof of `context.WithDeadlineCause`: `wp_WithDeadlineCauseX_of` (`WithDeadlineX.lean`) at the
context errors.
-/
module

public import Perennial.Spec.context.WithDeadlineCause
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.atomic.Value__Load
public import Perennial.Spec.time.Time__Before
public import Perennial.Spec.time.Until
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.context.cancelCtx__Done
public import Perennial.Spec.context.cancelCtx__Err
public import Perennial.Spec.context.cancelCtx__cancel
public import Perennial.Spec.context.cancelCtx__propagateCancel
public import Perennial.Spec.context.timerCtx__cancel
public import Perennial.Proof.context.WithDeadlineX

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

theorem context.WithDeadlineCause.wp_proof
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
    (wp_timerCtx_cancel : context.timerCtx.cancel.spec (GF := GF) (hG := hG)) :
    context.WithDeadlineCause.spec (GF := GF) (hG := hG) := fun parent parent_desc d cause => by
  iintro %Φ ⟨#Hpkg, #Hctx⟩ HΦ
  ihave #HX := isContextX_isContext _ _ $$ Hctx
  ihave #Hp := isContextX_isParentX _ iprop(True) _ _ $$ HX
  ihave #Hs := CtxErrs.sub_refl (CtxErrs.std (GF := GF) (fun _ => True))
  ihave #Hpar := deadlineParent_isParentX _ _ _ _ _ $$ Hp Hs
  ihave #HYC := CtxErrs.stdAll_hasCanceled $$ Hpkg
  ihave #HYD := CtxErrs.stdAll_hasDeadline cause $$ Hpkg
  iapply wp_WithDeadlineCauseX_of wp_Lock wp_Unlock wp_VLoad wp_Before wp_Until wp_AfterFunc
    wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_cancel wp_propagateCancel wp_timerCtx_cancel
    _ _ iprop(True) parent_desc.Values parent _ d cause $$ [$Hpkg $Hpar $HYC $HYD]
  inext
  iintro %ctx' %c %γ' %cancel %d' ⟨%hd, #Hcancel, %hs, #Hf, -, #Hc, -⟩
  iapply HΦ $$ %ctx' %γ' %cancel %d'
  isplitl []
  · ipureintro; exact hd
  isplitl []
  · iexact Hcancel
  isplitl []
  · iapply isContext_isContextX_of wp_VLoad
    iframe #
  · iapply ctxValueFrom_deadline ctx' parent c hs $$ Hf

end proof

end Perennial
