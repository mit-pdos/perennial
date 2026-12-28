/-
`WithCancel` for a parent with any errors (`isParentX`): `wp_WithCancelX_of`, from
`wp_WithCancel_genX_of` (any spec of the new context's `propagateCancel`) and `wp_withCancelX_of`
(`withCancel`, proved from its code). The new context may be given more errors than its parent has
(`CtxErrs.sub X Y`). The triples of `WithCancel` for `isContext` parents (`WithCancelGen.lean`,
`WithCancel.lean`) are these at the context errors. The specs they use are hypotheses; `Results.lean`
has them without them.
-/
module

public import Perennial.Proof.context.CancelCtxContext
public import Perennial.Spec.context.cancelCtx__propagateCancel

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- `Y = std A` has what a cancel function stores, if `A` allows `Canceled`'s value. -/
theorem CtxErrs.std_hasCanceled (A : GoInterface → Prop) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.context -∗
      □ (∀ e : GoInterface, globalAddr context.Canceled ↦□ e -∗ ⌜A e⌝) -∗
      CtxErrs.hasCanceled (CtxErrs.std A) := by
  iintro #Hpkg #HA
  unfold CtxErrs.hasCanceled
  imodintro
  iintro %e #He
  ihave #Hce := isCtxErr_of_Canceled _ $$ Hpkg He
  ihave %hA := HA $$ %e He
  simp only [CtxErrs.std_err, CtxErrs.std_cause]
  iframe #
  ipureintro; exact hA

/-- The set of all context errors has what a cancel function stores. -/
theorem CtxErrs.stdAll_hasCanceled :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.context -∗
      CtxErrs.hasCanceled (CtxErrs.std (fun _ => True)) := by
  iintro #Hpkg
  iapply CtxErrs.std_hasCanceled $$ Hpkg
  imodintro; iintro %e -; ipureintro; trivial

/-- `withCancel(parent)`, given a spec of `c.propagateCancel(parent, c)` for the new `c` (with `Pre`
and `Post`): allocates the `*cancelCtx` `c` with fresh ghost names `γ`, Done proposition `P` and
errors `X`, and sets its parent. -/
theorem wp_withCancelX_of
    (parent : GoInterfaceOk) (P Pre Post : IProp GF) (X : CtxErrs GF)
    (Hprop : ∀ (c : Loc) (γ : ContextNames),
      {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfX c γ P X ∗
          ctxField c ↦ (interface.nil : GoInterface) ∗ Pre }}
        (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
          (Val #(interface.ok parent)))
          (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
      {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) ∗ Post }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isClosedchanInit ∗ Pre }}
      (App (Val (@! context.withCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ : ContextNames), RET #c;
        isCancelCtxOfX c γ P X ∗ ctxField c ↦□ (interface.ok parent : GoInterface) ∗ Post }} := by
  wp_start as ⟨#Hcci, Hpre⟩
  wp_auto
  imod cancelCtx_allocX «$r0_ptr» P iprop(True) X $$ Hcci «$r0» [] with ⟨%γ, #Hc, FContext⟩
  · itrivial
  ihave #Hc' := isCancelCtxOfRX_X _ _ _ _ _ $$ Hc
  iapply wp_fupd
  wp_apply Hprop «$r0_ptr» γ $$ [$Hc' FContext Hpre] as ⟨HC, Hpost⟩
  · iframe
  dsimp only [ctxField]
  ipersist HC
  imodintro
  iapply HΦ
  iframe Hpost
  iframe #

/-- `WithCancel(parent)`, given a spec of `c.propagateCancel(parent, c)` (`wp_withCancelX_of`), for a
new `*cancelCtx` with the errors `Y` (which have `Canceled`, what its cancel function cancels it
with): the new `*cancelCtx` and its cancel function. -/
theorem wp_WithCancel_genX_of
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (parent : GoInterfaceOk) (P Pre Post : IProp GF) (Y : CtxErrs GF)
    (Hprop : ∀ (c : Loc) (γ : ContextNames),
      {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfX c γ P Y ∗
          ctxField c ↦ (interface.nil : GoInterface) ∗ Pre }}
        (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
          (Val #(interface.ok parent)))
          (Val #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c)))
      {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) ∗ Post }}) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ Pre ∗ isParentCtx parent ∗
        CtxErrs.hasCanceled Y }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) #cancel);
        cancelSpec cancel γ P ∗ isCancelCtxOfX c γ P Y ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗ Post }} := by
  wp_start as ⟨Hpre, #Hpar, #HY⟩
  ihave #Hcci := isClosedchanInit_of_init $$ Hpkg
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, _, ⟨%canceled, #Hcanceled, %hcanceled⟩, _⟩
  iunfold CtxErrs.hasCanceled at HY
  ihave #HYc := HY $$ %canceled Hcanceled
  icases HYc with ⟨#Hce, #Hca⟩
  wp_auto
  iapply wp_fupd
  wp_apply wp_withCancelX_of parent P Pre Post Y Hprop $$ [$Hcci $Hpre] as %c %γ ⟨#Hc, #Hf, Hpost⟩
  ipersist c
  imodintro
  iapply HΦ
  iframe Hpost
  iframe #
  unfold cancelSpec
  imodintro
  iintro %Φ' #Hp HΦ'
  wp_auto
  wp_apply wp_cancelCtx_cancel c γ P Y true canceled GoInterface.nil hcanceled $$ [$Hc $Hce]
    as #Hclosed
  · simp only [causeOf, ↓reduceIte]
    iframe #
  iapply HΦ' $$ Hclosed

/-- **`WithCancel(parent)` for a parent with the errors `X`** (`isParentX`, whose `Err()` borrows `T`
from the caller; `isContextX_isParentX` for a context), any proposition `PDone'` and errors `Y` for the
new context, which have the parent's and `Canceled`: the new context is a `*cancelCtx` with the
parent's deadline and the errors `Y`, whose Done proposition is `s.PDone ∨ PDone'` (it is done because
its parent is, or because its cancel function ran, which needs `□ PDone'`). -/
theorem wp_WithCancelX_of
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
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
          { s with PDone := iprop(s.PDone ∨ PDone'), Done_gn := γ' } ∗ T }} := by
  iintro %Φ ⟨#Hpkg, #Hpar, #Hs, #HY, HT⟩ HΦ
  iapply wp_WithCancel_genX_of wp_cancelCtx_cancel parent iprop(s.PDone ∨ PDone')
      iprop(isParentX X T parent s ∗ CtxErrs.sub X Y ∗ T) T Y
      (fun c γ => by
        iintro %Φ ⟨#Hpkg, #Hc, Hf, #Hpar, #Hs, HT⟩ HΦ
        ihave #Hl : □ (s.PDone -∗ iprop(s.PDone ∨ PDone')) $$ []
        · imodintro; iintro Hp; ileft; iexact Hp
        ihave #Hk := childCancelSpecX_cancelCtx_of wp_cancelCtx_cancel X Y c γ
          iprop(s.PDone ∨ PDone') s.PDone $$ [$Hpkg $Hc $Hs $Hl]
        iapply wp_propagateCancel c parent _ T $$ [Hf HT] HΦ
        iframe Hf HT
        isplitl []; · iexact Hpkg
        iright; ileft
        iexists X, s
        iframe #) $$ [HT]
  · iframe HT
    iframe #
    iapply isParentCtx_X X T parent s $$ Hpar
  inext
  iintro %c %γ %cancel ⟨#Hcancel, #Hc, #Hf, HT⟩
  iapply HΦ
  iframe HT
  iframe #
  isplitl []
  · iapply cancelSpec_weaken cancel γ _ PDone' $$ [] Hcancel
    imodintro; iintro H; iright; iexact H
  iunfold isParentX at Hpar
  icases Hpar with ⟨#Hdl, -⟩
  iapply isContextX_cancelCtx_of wp_cancelCtx_Done wp_cancelCtx_Err Y c γ _ parent _ rfl rfl
  iframe #

/-- **`WithCancel(parent)` for a parent of unknown type with the errors `X`** (`isForeignParentX`): the
new context is the same as `wp_WithCancelX_of`'s. -/
theorem wp_WithCancel_foreign_of
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (wp_propagateCancel : context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (X Y : CtxErrs GF) (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) (PDone' : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isForeignParentX X parent s ∗ CtxErrs.sub X Y ∗
        CtxErrs.hasCanceled Y }}
      (App (Val (@! context.WithCancel)) (Val #(interface.ok parent)))
    {{ (c : Loc) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) #cancel);
        cancelSpec cancel γ' PDone' ∗ isCancelCtxOfX c γ' iprop(s.PDone ∨ PDone') Y ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗
        isContextX Y (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c)
          { s with PDone := iprop(s.PDone ∨ PDone'), Done_gn := γ' } }} := by
  iintro %Φ ⟨#Hpkg, #Hpar, #Hs, #HY⟩ HΦ
  iapply wp_WithCancel_genX_of wp_cancelCtx_cancel parent iprop(s.PDone ∨ PDone')
      iprop(isForeignParentX X parent s ∗ CtxErrs.sub X Y) iprop(True) Y
      (fun c γ => by
        iintro %Φ ⟨#Hpkg, #Hc, Hf, #Hpar, #Hs⟩ HΦ
        ihave #Hl : □ (s.PDone -∗ iprop(s.PDone ∨ PDone')) $$ []
        · imodintro; iintro Hp; ileft; iexact Hp
        ihave #Hk := childCancelSpecX_cancelCtx_of wp_cancelCtx_cancel X Y c γ
          iprop(s.PDone ∨ PDone') s.PDone $$ [$Hpkg $Hc $Hs $Hl]
        ihave #Hkd := childDoneSpec_cancelCtx_of wp_cancelCtx_Done Y c γ _ $$ [$Hpkg $Hc]
        iapply wp_propagateCancel c parent _ iprop(True) $$ [Hf] HΦ
        iframe Hf
        isplitl []; · iexact Hpkg
        isplitl []; · itrivial
        iright; iright
        iexists X, s
        iframe #) $$ []
  · iframe #
    iapply isParentCtx_foreign X parent s $$ Hpar
  inext
  iintro %c %γ %cancel ⟨#Hcancel, #Hc, #Hf, -⟩
  iapply HΦ
  iframe #
  isplitl []
  · iapply cancelSpec_weaken cancel γ _ PDone' $$ [] Hcancel
    imodintro; iintro H; iright; iexact H
  iunfold isForeignParentX at Hpar
  icases Hpar with ⟨#Hdl, -⟩
  iapply isContextX_cancelCtx_of wp_cancelCtx_Done wp_cancelCtx_Err Y c γ _ parent _ rfl rfl
  iframe #

end wps

end context

end Perennial
