/-
`WithDeadlineCause`, `WithDeadline` and `WithTimeout` for a parent with any errors (`isParentX`) or
one that is never done (`nilDoneCtx`): `wp_WithDeadlineCauseX_of`, `wp_WithDeadlineX_of` and
`wp_WithTimeoutX_of`, proved from their code. The new context may be given more errors than its
parent has. The triples for `isContext` parents (`WithDeadlineCause.lean`) and for `Background()`
(`WithDeadlineBackground.lean`) are these at the context errors. The specs they use are hypotheses;
`Results.lean` has them without them.
-/
module

public import Perennial.Proof.context.TimerCtx
public import Perennial.Proof.context.WithCancelX
public import Perennial.Proof.context.BackgroundCtx
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.atomic.Value__Load
public import Perennial.Spec.time.Time__Before
public import Perennial.Spec.time.Time__Add
public import Perennial.Spec.time.Now
public import Perennial.Spec.time.Until
public import Perennial.Spec.time.AfterFunc
public import Perennial.Spec.context.cancelCtx__propagateCancel
public import Perennial.Spec.context.timerCtx__cancel

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

/-- What `WithDeadlineCause` returns: a `*timerCtx`, whose embedded `*cancelCtx` is `c`, or, if the
parent's deadline is earlier, the `*cancelCtx` `c`. -/
def isDeadlineCtx [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
    (ctx' : GoInterfaceOk) (c : Loc) : Prop :=
  ctx' = interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c ∨
    ∃ t : Loc, ctx' = interface.mk (go.GoType.PointerType context.timerCtx.ty) #t ∧ c = tcc t

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- A parent of `WithDeadlineCause` with the deadline `dl`, for a new context with the errors `Y`:
never done and without a deadline, or a parent whose errors `X` are among `Y`'s (`isParentX`). -/
def deadlineParent (X : CtxErrs GF) (T : IProp GF) (Y : CtxErrs GF) (parent : GoInterfaceOk)
    (dl : Option time.Time) : IProp GF :=
  iprop(deadlineSpec parent dl ∗
    ((nilDoneCtx parent ∗ ⌜dl = none⌝) ∨
      (∃ s : ContextDesc (IProp GF), ⌜s.Deadline = dl⌝ ∗ isParentX X T parent s ∗ CtxErrs.sub X Y)))

instance deadlineParent_persistent (X : CtxErrs GF) (T : IProp GF) (Y : CtxErrs GF)
    (parent : GoInterfaceOk) (dl : Option time.Time) : Persistent (deadlineParent X T Y parent dl) := by
  unfold deadlineParent deadlineSpec; infer_instance

theorem deadlineParent_isParentX (X : CtxErrs GF) (T : IProp GF) (Y : CtxErrs GF)
    (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    ⊢ isParentX X T parent s -∗ CtxErrs.sub X Y -∗ deadlineParent X T Y parent s.Deadline := by
  iintro #Hpar #Hs
  unfold deadlineParent
  isplitl []
  · iunfold isParentX at Hpar
    icases Hpar with ⟨#Hdl, -⟩
    iexact Hdl
  iright
  iexists s
  iframe #
  ipureintro; rfl

theorem deadlineParent_nilDone (X : CtxErrs GF) (T : IProp GF) (Y : CtxErrs GF)
    (parent : GoInterfaceOk) :
    ⊢ nilDoneCtx parent -∗ deadlineSpec parent none -∗ deadlineParent X T Y parent none := by
  iintro #Hnd #Hdl
  unfold deadlineParent
  isplitl []
  · iexact Hdl
  ileft
  iframe #
  ipureintro; rfl

/-- The new context answers its parent's values. -/
theorem ctxValueFrom_deadline (ctx' parent : GoInterfaceOk) (c : Loc) (h : isDeadlineCtx ctx' c) :
    ctxField c ↦□ (interface.ok parent : GoInterface) ⊢ ctxValueFrom (GF := GF) parent ctx' := by
  rcases h with h | ⟨t, h, hc⟩
  · subst h; exact ctxValueFrom_cancel c parent
  · subst h hc; exact ctxValueFrom_timer t parent

/-- The set of all context errors has what a timer stores, whatever its cause. -/
theorem CtxErrs.stdAll_hasDeadline (cause : GoInterface) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.context -∗
      CtxErrs.hasDeadline (CtxErrs.std (fun _ => True)) cause := by
  iintro #Hpkg
  unfold CtxErrs.hasDeadline
  imodintro
  iintro %e #He
  ihave #Hce := isCtxErr_of_DeadlineExceeded _ $$ Hpkg He
  simp only [CtxErrs.std_err, CtxErrs.std_cause]
  iframe #

/-- **`WithDeadlineCause(parent, d, cause)`** for a parent with any errors or one that is never done
(`deadlineParent`), and errors `Y` for the new context, which have the parent's, `Canceled`, and what
the timer stores: `DeadlineExceeded`, with `cause` (or `DeadlineExceeded` if it is `nil`). The new
context's deadline is `d`, or the parent's if that is earlier; it has fresh ghost names, the errors `Y`
and the Done proposition `True` (its cancel function needs nothing). -/
theorem wp_WithDeadlineCauseX_of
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
        T }} := by
  have wp_err_Load := wp_err_LoadX_of wp_VLoad
  have wp_WithCancel := wp_WithCancelX_of wp_cancelCtx_cancel wp_propagateCancel wp_cancelCtx_Done
    wp_cancelCtx_Err
  wp_start as ⟨#Hpar, #HYC, #HYD, HT⟩
  ihave #Hcci := isClosedchanInit_of_init $$ Hpkg
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, _, ⟨%canceled, #Hcanceled, %hcanceled⟩, ⟨%dexc, #Hdexc, %hdexc⟩, _⟩
  ihave #HYC2 := HYC
  iunfold CtxErrs.hasCanceled at HYC2
  ihave #HC := HYC2 $$ %canceled Hcanceled
  icases HC with ⟨#HceC, #HcaC⟩
  iunfold CtxErrs.hasDeadline at HYD
  ihave #HD := HYD $$ %dexc Hdexc
  icases HD with ⟨#HceD, #HcaD⟩
  ihave #HcaC' : Y.cause (causeOf canceled GoInterface.nil) $$ []
  · simp only [causeOf]; iexact HcaC
  iclear HcaC
  ihave #HcaC := HcaC'
  iunfold deadlineParent at Hpar
  icases Hpar with ⟨#HDl, #Hcase⟩
  ihave #Hpc : isParentCtx parent $$ []
  · icases Hcase with (⟨#Hnd, -⟩ | ⟨%s, -, #Hp, -⟩)
    · iapply isParentCtx_nilDone $$ Hnd
    · iapply isParentCtx_X X T parent s $$ Hp
  ihave #HDeadline := HDl
  iunfold deadlineSpec at HDeadline
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply HDeadline as %tdl %htdl
  cases dl
  case' some cur =>
    have htdl : tdl = cur := htdl
    subst tdl
    wp_auto
    wp_apply wp_Before
    generalize time.Time.before _ _ = b
    cases b
    case true =>
      icases Hcase with (⟨-, %h⟩ | ⟨%s, %hdl, #Hp, #Hs⟩)
      · cases h
      wp_auto
      wp_apply wp_WithCancel X Y T parent s iprop(True) $$ [$Hp $Hs $HYC $HT]
        as %c %γ' %cancel ⟨#Hcancel, #Hc, #Hf, -, HT⟩
      iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c) %c %γ' %cancel %cur
      iframe HT
      isplitl []
      · ipureintro; right; rfl
      isplitl []
      · unfold cancelSpec
        imodintro
        iintro %Φ' - HΦ'
        iapply Hcancel
        · imodintro; itrivial
        inext; iintro -; iapply HΦ' $$ []; itrivial
      isplitl []
      · ipureintro; exact Or.inl rfl
      isplitl []
      · iexact Hf
      isplitl []
      · iexists _; iexact Hc
      ihave #HcX := isContextX_cancelCtx_of wp_cancelCtx_Done wp_cancelCtx_Err Y c γ' _ parent
        { Values := vs, Deadline := some cur, Done_gn := γ', PDone := iprop(s.PDone ∨ True) } rfl rfl $$
        [$Hpkg $Hc $Hf $HDl]
      iapply isContextX_mono Y Y _ _ iprop(True) $$ [] [] HcX
      · iapply CtxErrs.sub_refl
      · imodintro; iintro -; itrivial
  case' none =>
    clear htdl
  all_goals
    wp_auto
    iStructNamedPrefix «$r0» "T"
    ipersist c
    ipersist cause
    ihave HtR : timerR «$r0_ptr» $$ [Ttimer]
    · unfold timerR; iexists _; iframe; ileft; ipureintro; rfl
    imod cancelCtx_allocX (tcc «$r0_ptr») iprop(True) (timerR «$r0_ptr») Y $$ Hcci TcancelCtx HtR
      with ⟨%γ, #Hc, Hf⟩
    ipersist Tdeadline
    wp_apply wp_propagateCancel (tcc «$r0_ptr») parent _ T $$ [Hf HT] as ⟨Hf, HT⟩
    · iframe Hf HT
      icases Hcase with (⟨#Hnd, -⟩ | ⟨%s, -, #Hp, #Hs⟩)
      · ileft; iexact Hnd
      · iright; ileft
        iexists X, s
        isplitl []; · iexact Hp
        iapply childCancelSpecX_timerCtx_of wp_timerCtx_cancel X Y «$r0_ptr» γ s.PDone
        iframe #
    ipersist Hf
    ihave #Hc' := isCancelCtxOfRX_X _ _ _ _ _ $$ Hc
    ihave #Hrm : (∃ parent : GoInterfaceOk,
        ctxField (tcc «$r0_ptr») ↦□ (interface.ok parent : GoInterface) ∗ isParentCtx parent) $$ []
    · iexists parent; iframe #
    imod machineClockLb_min (L := hG.goose_localGS) with #Hclk0
    wp_apply (wp_Until _) $$ [$Hclk0] as %dur -
    wp_if_destruct
    · wp_apply wp_timerCtx_cancel «$r0_ptr» γ Y true dexc cause hdexc $$ [$Hc $HceD $HcaD] as -
      · simp only [↓reduceIte]; iexact Hrm
      iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.timerCtx.ty) #«$r0_ptr») %(tcc «$r0_ptr») %γ
      iframe HT
      isplitl []
      · ipureintro; left; rfl
      isplitl []
      · imodintro
        iintro %Φ' - HΦ'
        wp_auto
        wp_apply wp_timerCtx_cancel «$r0_ptr» γ Y false canceled GoInterface.nil hcanceled $$ [$Hc $HceC $HcaC]
          as -
        · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
        iapply HΦ' $$ []; itrivial
      isplitl []
      · ipureintro; exact Or.inr ⟨_, rfl, rfl⟩
      isplitl []
      · iexact Hf
      isplitl []
      · iexists iprop(True); iapply isCancelCtxOfRX_X $$ Hc
      iapply isContextX_timerCtx_of wp_cancelCtx_Done wp_cancelCtx_Err Y «$r0_ptr» γ d _ rfl rfl rfl
      isplitl []; · iexact Hpkg
      isplitl []; · iapply isCancelCtxOfRX_X $$ Hc
      iexact Tdeadline
    · ihave #Hc2 := Hc
      iunfold isCancelCtxOfRX at Hc2
      icases Hc2 with ⟨#Hmu, -, -⟩
      icases Hmu with ⟨%γm, #Hmu⟩
      wp_apply wp_Lock $$ [$Hmu] as ⟨Hlocked, Hlk⟩
      iunfold cancelCtxLockInv at Hlk
      icases Hlk with ⟨%children, %cause0, %od, %closed, Hchildren, Hcause, #Hcau, Hcl, Hod, HR⟩
      iunfold timerR at HR
      icases HR with ⟨%tm0, Htm0, Htm0r⟩
      wp_apply wp_err_Load (tcc «$r0_ptr») γ iprop(True) Y false $$ [$Hc'] as %e ⟨-, -⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      cases e with
      | nil =>
        wp_auto
        wp_apply wp_AfterFunc as %tm #Htm
        · wp_auto
          wp_apply wp_timerCtx_cancel «$r0_ptr» γ Y true dexc cause hdexc $$ [$Hc $HceD $HcaD] as -
          · simp only [↓reduceIte]; iexact Hrm
          itrivial
        wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hcl Hod Htm0]
        · inext; unfold cancelCtxLockInv; iexists children, cause0, od, closed; iframe; iframe Hcau
          unfold timerR; iexists tm; iframe; iright; iexact Htm
        iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.timerCtx.ty) #«$r0_ptr») %(tcc «$r0_ptr») %γ
        iframe HT
        isplitl []
        · ipureintro; left; rfl
        isplitl []
        · imodintro
          iintro %Φ' - HΦ'
          wp_auto
          wp_apply wp_timerCtx_cancel «$r0_ptr» γ Y true canceled GoInterface.nil hcanceled $$ [$Hc $HceC $HcaC]
            as -
          · simp only [↓reduceIte]; iframe #
          iapply HΦ' $$ []; itrivial
        isplitl []
        · ipureintro; exact Or.inr ⟨_, rfl, rfl⟩
        isplitl []
        · iexact Hf
        isplitl []
        · iexists iprop(True); iapply isCancelCtxOfRX_X $$ Hc
        iapply isContextX_timerCtx_of wp_cancelCtx_Done wp_cancelCtx_Err Y «$r0_ptr» γ d _ rfl rfl rfl
        isplitl []; · iexact Hpkg
        isplitl []; · iapply isCancelCtxOfRX_X $$ Hc
        iexact Tdeadline
      | ok ie =>
        wp_auto
        wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hcl Hod Htm0 Htm0r]
        · inext; unfold cancelCtxLockInv; iexists children, cause0, od, closed; iframe; iframe Hcau
          unfold timerR; iexists tm0; iframe
        iapply HΦ $$ %(interface.mk (go.GoType.PointerType context.timerCtx.ty) #«$r0_ptr») %(tcc «$r0_ptr») %γ
        iframe HT
        isplitl []
        · ipureintro; left; rfl
        isplitl []
        · imodintro
          iintro %Φ' - HΦ'
          wp_auto
          wp_apply wp_timerCtx_cancel «$r0_ptr» γ Y true canceled GoInterface.nil hcanceled $$ [$Hc $HceC $HcaC]
            as -
          · simp only [↓reduceIte]; iframe #
          iapply HΦ' $$ []; itrivial
        isplitl []
        · ipureintro; exact Or.inr ⟨_, rfl, rfl⟩
        isplitl []
        · iexact Hf
        isplitl []
        · iexists iprop(True); iapply isCancelCtxOfRX_X $$ Hc
        iapply isContextX_timerCtx_of wp_cancelCtx_Done wp_cancelCtx_Err Y «$r0_ptr» γ d _ rfl rfl rfl
        isplitl []; · iexact Hpkg
        isplitl []; · iapply isCancelCtxOfRX_X $$ Hc
        iexact Tdeadline

/-- **`WithDeadline(parent, d)`** (see `wp_WithDeadlineCauseX_of`): `WithDeadlineCause(parent, d, nil)`. -/
theorem wp_WithDeadlineX_of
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
        T }} := by
  have wp_WDC := wp_WithDeadlineCauseX_of wp_Lock wp_Unlock wp_VLoad wp_Before
    wp_Until wp_AfterFunc wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_cancel wp_propagateCancel
    wp_timerCtx_cancel
  wp_start as ⟨#Hpar, #HYC, #HYD, HT⟩
  wp_auto
  wp_apply wp_WDC X Y T vs parent dl d _ $$ [$Hpar $HYC $HYD $HT]
    as %ctx' %c %γ' %cancel %d' ⟨%hd, #Hcancel, %hs, #Hf, #Hc, #HcX, HT⟩
  wp_end
  iframe HT
  iframe #
  ipureintro; exact ⟨hd, hs⟩

/-- **`WithTimeout(parent, timeout)`** (see `wp_WithDeadlineCauseX_of`):
`WithDeadline(parent, time.Now().Add(timeout))`, some deadline `d'`. -/
theorem wp_WithTimeoutX_of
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
        T }} := by
  have wp_WD := wp_WithDeadlineX_of wp_Lock wp_Unlock wp_VLoad wp_Before
    wp_Until wp_AfterFunc wp_cancelCtx_Done wp_cancelCtx_Err wp_cancelCtx_cancel wp_propagateCancel
    wp_timerCtx_cancel
  wp_start as ⟨#Hpar, #HYC, #HYD, HT⟩
  imod machineClockLb_min (L := hG.goose_localGS) with #Hclk
  wp_auto
  wp_apply (wp_Now _) $$ [$Hclk] as %now -
  wp_apply wp_TAdd as %d -
  wp_apply wp_WD X Y T vs parent dl d $$ [$Hpar $HYC $HYD $HT]
    as %ctx' %c %γ' %cancel %d' ⟨-, #Hcancel, %hs, #Hf, #Hc, #HcX, HT⟩
  wp_end
  iframe HT
  iframe #
  ipureintro; exact hs

end wps

end context

end Perennial
