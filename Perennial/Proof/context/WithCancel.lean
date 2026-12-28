/-
The proof of `context.WithCancel` (for a `*cancelCtx` parent), from `wp_WithCancel_ctx_of`.
-/
module

public import Perennial.Spec.context.WithCancel
public import Perennial.Spec.sync.atomic.Value__Load
public import Perennial.Spec.context.cancelCtx__Done
public import Perennial.Spec.context.cancelCtx__Err
public import Perennial.Spec.context.cancelCtx__Value
public import Perennial.Spec.context.cancelCtx__cancel
public import Perennial.Spec.context.cancelCtx__propagateCancel
public import Perennial.Spec.context.withCancel_
public import Perennial.Proof.context.CancelCtxContext
public import Perennial.Proof.context.PropagateCancel
public import Perennial.Proof.context.WithCancelGen

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `wp_WithCancel_ctx_of`, which needs only that the parent is a context. -/
theorem context.WithCancel.wp_proof
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Value : context.cancelCtx.Value.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_withCancel : context.withCancel.spec (GF := GF) (hG := hG)) :
    context.WithCancel.spec (GF := GF) (hG := hG) := fun PDone' ctx ctx_desc => by
  iintro %Φ ⟨#Hpkg, #Hctx, -⟩ HΦ
  iapply wp_WithCancel_ctx_of wp_withCancel wp_cancelCtx_cancel wp_propagateCancel wp_cancelCtx_Done
    wp_cancelCtx_Err wp_cancelCtx_Value wp_VLoad ctx ctx_desc PDone' $$ [$Hpkg $Hctx]
  inext
  iintro %ctx' %γ' %cancel ⟨#Hcancel, #Hc, #Hcc, #Hv⟩
  iapply HΦ
  iunfold cancelSpec at Hcancel
  iframe #

end proof

end Perennial
