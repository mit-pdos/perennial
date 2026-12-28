/-
`parentCancelCtx(c)` and `Cause(c)` for a parent `c` of unknown type (`isForeignParentX`), proved from
their code: `parentCancelCtx` may find a `*cancelCtx` or not, and `Cause`, once `c` is done, returns the
found one's cause, or `c.Err()` if there is none or it is not cancelled. The specs they use are
hypotheses.
-/
module

public import Perennial.Proof.context.CancelCtxCells
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section never
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- **`ch` is the Done channel of a context that is never done** (persistent): a channel nobody closes or
sends on, such as a package's own `make(chan struct{})` (`isNeverDoneCh_alloc`), which a context type of
that package returns from `Done()`. -/
def isNeverDoneCh (ch : GoChan) : IProp GF :=
  iprop(∃ (γ : ContextNames) (γch : ChanNames), isContextDone (cdesc γ iprop(False)) ch γch ∗
    dghostVar γ.closedGn .discard false)

instance isNeverDoneCh_persistent (ch : GoChan) : Persistent (isNeverDoneCh (GF := GF) ch) := by
  unfold isNeverDoneCh; infer_instance

/-- A new channel whose permission is given up for good is never done. -/
theorem isNeverDoneCh_alloc (E : CoPset) (ch : GoChan) (γch : ChanNames) :
    ⊢ isChan ch γch Unit -∗ ownChan γch Unit .Idle ={E}=∗ isNeverDoneCh (GF := GF) ch := by
  iintro #Hch Hoc
  imod dghostVar_alloc (some ch) with ⟨%gd, Hd⟩
  imod dghostVar_alloc false with ⟨%gc, Hc⟩
  imod dghostVar_persist _ _ _ $$ Hd with #Hd
  imod dghostVar_persist _ _ _ $$ Hc with #Hc
  imod alloc_broadcast_chan iprop(False ∗ ContextClosed ⟨gd, gc⟩) γch ch $$ Hch Hoc with Hbc
  ihave #Hbc := ownBroadcastChan_Unknown _ _ _ $$ Hbc
  imodintro
  unfold isNeverDoneCh
  iexists ⟨gd, gc⟩, γch
  isplitl []
  · iapply isContextDone_of_broadcast $$ [] Hbc
    iexact Hd
  · iexact Hc

end never

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- What `parentCancelCtx` returns: with `true`, a valid `*cancelCtx` whose errors are among `X`'s and
whose Done proposition gives `P`. -/
def parentFoundX (X : CtxErrs GF) (P : IProp GF) (p : Loc) (ok : Bool) : IProp GF :=
  if ok then iprop(∃ (γp : ContextNames) (Pp : IProp GF) (Xp : CtxErrs GF),
    isCancelCtxOfX p γp Pp Xp ∗ CtxErrs.sub Xp X ∗ □ (□ Pp -∗ P)) else iprop(True)

instance parentFoundX_persistent (X : CtxErrs GF) (P : IProp GF) (p : Loc) (ok : Bool) :
    Persistent (parentFoundX X P p ok) := by
  unfold parentFoundX; split <;> infer_instance

/-- **`parentCancelCtx(c)` for a parent of unknown type.** -/
theorem wp_parentCancelCtx_foreign_of
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isForeignParentX X c s }}
      (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok c)))
    {{ (p : Loc) (ok : Bool), RET (PairV #p #ok); parentFoundX X s.PDone p ok }} := by
  have wp_done_Load := wp_done_LoadX_of wp_VLoad
  iintro %Φ ⟨#Hpkg, #Hpar⟩ HΦ
  ihave #Hi := isInit_access $$ Hpkg
  icases Hi with ⟨_, ⟨%closed, #Hclosed⟩, _⟩
  iunfold isForeignParentX at Hpar
  icases Hpar with ⟨-, #HDone, -, #HValue, -, -⟩
  iunfold doneSpec at HDone
  wp_func_call
  wp_call
  wp_auto
  wp_apply HDone as %done %γdone #Hdone
  by_cases h1 : done = closed
  · simp only [h1, _root_.decide_true]
    wp_auto
    iapply HΦ
    simp only [parentFoundX, Bool.false_eq_true, ↓reduceIte]
    itrivial
  ihave #Hch := isContextDone_is_chan _ _ _ $$ Hdone
  ihave %hnn := isChan_ne_nil _ _ $$ Hch
  rw [decide_eq_false h1]
  wp_auto
  rw [decide_eq_false hnn]
  wp_auto
  unfold cancelCtxKeyAny
  wp_apply HValue as %v #Hv
  cases v with
  | nil =>
    wp_auto
    iapply HΦ
    simp only [parentFoundX, Bool.false_eq_true, ↓reduceIte]
    itrivial
  | ok ii =>
    by_cases hty : ii.ty = go.GoType.PointerType context.cancelCtx.ty
    · simp only [foundCancelCtxX, hty, ↓reduceIte, _root_.decide_true]
      icases Hv with ⟨%p, %γp, %Pp, %Xp, %hv, #Hc, #Hs, #Hw⟩
      rw [hv]
      wp_auto
      wp_apply wp_done_Load p γp Pp Xp $$ [$Hpkg $Hc] as %och -
      cases och with
      | none =>
        unfold doneAny
        wp_auto
        have h3 : decide (zero_val GoChan = done) = false := by
          simp only [decide_eq_false_iff_not]; exact fun h => hnn h.symm
        simp only [h3]
        wp_auto
        iapply HΦ
        simp only [parentFoundX, Bool.false_eq_true, ↓reduceIte]
        itrivial
      | some ch =>
        unfold doneAny
        wp_auto
        by_cases h4 : ch = done
        · simp only [h4, _root_.decide_true]
          wp_auto
          iapply HΦ
          simp only [parentFoundX, ↓reduceIte]
          iexists γp, Pp, Xp
          iframe #
        · simp only [h4, _root_.decide_false]
          wp_auto
          iapply HΦ
          simp only [parentFoundX, Bool.false_eq_true, ↓reduceIte]
          itrivial
    · simp only [hty, ↓reduceIte, _root_.decide_false]
      wp_auto
      iapply HΦ
      simp only [parentFoundX, Bool.false_eq_true, ↓reduceIte]
      itrivial

/-- **`Cause(c)` for a parent of unknown type, once it is done**: one of `X`'s causes. -/
theorem wp_Cause_foreign_closed_of
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isForeignParentX X c s ∗
        ContextClosed s.Done_gn }}
      (App (Val (@! context.Cause)) (Val #(interface.ok c)))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ ∗ X.cause e }} := by
  iintro %Φ ⟨#Hpkg, #Hpar, #Hcl⟩ HΦ
  iunfold isForeignParentX at Hpar
  icases Hpar with ⟨-, -, #HErrDone, #HValue, -, #HEC⟩
  iunfold errDoneSpec at HErrDone
  wp_func_call
  wp_call
  wp_auto
  wp_apply HErrDone $$ Hcl as %err %ht #He
  cases err with
  | nil => exact absurd ht id
  | ok ierr =>
    wp_auto
    unfold cancelCtxKeyAny
    wp_apply HValue as %v #Hv
    cases v with
    | nil =>
      wp_auto
      iapply HΦ
      isplitl []; · ipureintro; simp
      iapply HEC $$ He
    | ok ii =>
      by_cases hty : ii.ty = go.GoType.PointerType context.cancelCtx.ty
      · simp only [foundCancelCtxX, hty, ↓reduceIte, _root_.decide_true]
        icases Hv with ⟨%p, %γp, %Pp, %Xp, %hv, #Hc, #Hs, #Hw⟩
        rw [hv]
        wp_auto
        iunfold isCancelCtxOfX at Hc
        icases Hc with ⟨%R, #Hc⟩
        iunfold isCancelCtxOfRX at Hc
        iNamed Hc
        icases Hmu with ⟨%γm, #Hmu⟩
        wp_apply wp_Lock $$ [$Hmu] as ⟨Hlocked, Hlk⟩
        unfold cancelCtxLockInv
        icases Hlk with ⟨%children, %cause, %od, %closed, Hchildren, Hcause, #Hcau, Hclo, Hod, HR⟩
        wp_auto
        wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hclo Hod HR]
        · inext; iexists children, cause, od, closed; iframe; iframe #
        cases closed
        · simp only [causeInv, Bool.false_eq_true, ↓reduceIte]
          icases Hcau with %hcau
          subst hcau
          wp_auto
          iapply HΦ
          isplitl []; · ipureintro; simp
          iapply HEC $$ He
        · simp only [causeInv, ↓reduceIte]
          icases Hcau with ⟨%hne, #Hca⟩
          cases cause with
          | nil => exact absurd rfl hne
          | ok ic =>
          wp_auto
          iapply HΦ
          isplitl []; · ipureintro; simp
          iapply CtxErrs.sub_cause $$ Hs Hca
      · simp only [hty, ↓reduceIte, _root_.decide_false]
        wp_auto
        iapply HΦ
        isplitl []; · ipureintro; simp
        iapply HEC $$ He

/-- What the proof of `propagateCancel` uses of a parent that is not never-done, of either kind: with an
innermost `*cancelCtx` that is known (`fgn = false`) or of unknown type (`fgn = true`). (A definition, so
that `wp_start` does not step the calls in it.) -/
def propagateParent (fgn : Bool) (X : CtxErrs GF) (T : IProp GF) (parent : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) (k : GoInterface) : IProp GF :=
  iprop(doneSpec parent s ∗
      -- `Err()` and `Cause`, once the parent is done
      □ (∀ Φ : val → IProp GF, ContextClosed s.Done_gn -∗ T -∗
        ▷ (∀ err : GoInterface, ⌜isTypedErr err⌝ -∗ X.err err -∗ T -∗ Φ #err) -∗
        WP (App (Val #(methods parent.ty go!"Err" parent.v)) (Val #())) {{ Φ }}) ∗
      □ (∀ Φ : val → IProp GF, ContextClosed s.Done_gn -∗ T -∗
        ▷ (∀ e : GoInterface, ⌜e ≠ interface.nil⌝ -∗ X.cause e -∗ T -∗ Φ #e) -∗
        WP (App (Val (@! context.Cause)) (Val #(interface.ok parent))) {{ Φ }}) ∗
      -- a known parent's Done channel is `closedchan` only once it is done
      □ (∀ (ch cch : GoChan) (γch : ChanNames), ⌜fgn = false⌝ -∗ isContextDone s ch γch -∗
        globalAddr context.closedchan ↦□ cch ={⊤}=∗
        ⌜ch ≠ cch⌝ ∨ (▷ □ s.PDone ∗ ContextClosed s.Done_gn)) ∗
      □ (∀ (ch cch : GoChan) (γch : ChanNames),
        ⌜fgn = true ∨ ch ≠ cch⌝ -∗ isContextDone s ch γch -∗
        globalAddr context.closedchan ↦□ cch -∗ ∀ Φ : val → IProp GF,
        ▷ (∀ (p : Loc) (ok : Bool), ⌜ok = false → fgn = true⌝ -∗ parentFoundX X s.PDone p ok -∗
          Φ (PairV #p #ok)) -∗
        WP (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok parent))) {{ Φ }}) ∗
      □ (⌜fgn = true⌝ -∗ isForeignParentX X parent s ∗ childDoneSpec k))

instance propagateParent_persistent (fgn : Bool) (X : CtxErrs GF) (T : IProp GF)
    (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) (k : GoInterface) :
    Persistent (propagateParent fgn X T parent s k) := by
  unfold propagateParent; infer_instance

/-- Such a channel is the Done channel of a context with any Done proposition, which is never done. -/
theorem isNeverDoneCh_done (ch : GoChan) :
    isNeverDoneCh (GF := GF) ch ⊢ ∃ (γ : ContextNames) (γch : ChanNames),
      (∀ P : IProp GF, isContextDone (cdesc γ P) ch γch) ∗ □ (ContextClosed γ -∗ False) := by
  iintro #H
  iunfold isNeverDoneCh at H
  icases H with ⟨%γ, %γch, #Hd, #Hc⟩
  iexists γ, γch
  isplitl []
  · iintro %P
    iapply isContextDone_weaken (cdesc γ iprop(False)) P $$ [] Hd
    imodintro; iintro H; iexfalso; iexact H
  · imodintro
    iintro #Hcl
    iunfold ContextClosed at Hcl
    ihave %h := dghostVar_agree _ _ _ _ _ $$ Hc Hcl
    cases h

end wps

end context

end Perennial
