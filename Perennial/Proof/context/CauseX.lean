/-
`Cause(ctx)` for a context with any errors `X` (`isParentX`, `isContextX`): `wp_CauseX_of`, at any
time, and `wp_Cause_closed_of`, once the context is done. Both from `wp_Cause_core_of`, proved from
`Cause`'s code, with the specs it uses as hypotheses (`Results.lean` has them without). `Cause.spec`
is the first at the context errors.
-/
module

public import Perennial.Proof.context.CtxValue
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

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

/-- `Cause(ctx)`, given what `ctx.Err()` returns (`Q`; if `cl`, a non-`nil` error also says that `ctx`
is done): `nil` if `Err()` does; otherwise the cause of `ctx`'s innermost `*cancelCtx`, one of `X`'s,
or, if that has none, which is so only if it is not canceled, the error `Err()` returned. -/
theorem wp_Cause_core_of
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (ctx : GoInterfaceOk) (s : ContextDesc (IProp GF))
    (Q : GoInterface → IProp GF) (cl : Bool) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ innerCancelCtxX X ctx s ∗
      (∀ Φ : val → IProp GF,
        ▷ (∀ err : GoInterface, Q err -∗
          □ (⌜cl = true⌝ -∗ ⌜err ≠ interface.nil⌝ -∗ ContextClosed s.Done_gn) -∗ Φ #err) -∗
        WP (App (Val #(methods ctx.ty go!"Err" ctx.v)) (Val #())) {{ Φ }}) ⊢
      ▷ (∀ e : GoInterface,
          ((⌜e = interface.nil⌝ ∗ Q interface.nil) ∨
            (∃ err : GoInterface, ⌜err ≠ interface.nil⌝ ∗ ⌜e ≠ interface.nil⌝ ∗ Q err ∗
              (X.cause e ∨ ⌜cl = false ∧ e = err⌝))) -∗ Φ #e) -∗
      WP (App (Val (@! context.Cause)) (Val #(interface.ok ctx))) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hi, HErr⟩ HΦ
  iunfold innerCancelCtxX at Hi
  icases Hi with ⟨%pc, %Pp, %Xp, #Hpv, #Hc, #Hs, -⟩
  wp_func_call
  wp_call
  wp_auto
  wp_apply HErr as %err HQ #Hcl
  cases err with
  | nil =>
    wp_auto
    iapply HΦ
    ileft
    iframe HQ
    ipureintro; rfl
  | ok ierr =>
    wp_auto
    unfold cancelCtxKeyAny
    wp_apply ctxValue_Value ctx _ _ $$ [$Hpkg $Hpv] as %w %hw
    subst hw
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
    cases closed
    · simp only [causeInv, Bool.false_eq_true, ↓reduceIte]
      icases Hcau with %hcau
      subst hcau
      icases Hclo with ⟨Hcg, Hch⟩
      ihave %hf : ⌜cl = false⌝ $$ [Hcg]
      · cases cl
        · ipureintro; rfl
        · ihave #Hcl' := Hcl $$ %rfl %(by simp)
          iunfold ContextClosed at Hcl'
          ihave %h := dghostVar_agree _ _ _ _ _ $$ Hcl' Hcg
          cases h
      wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hcg Hch Hod HR]
      · inext; iexists children, interface.nil, od, false
        simp only [Bool.false_eq_true, ↓reduceIte, named]
        iframe
      iapply HΦ
      iright
      iexists (GoInterface.ok ierr)
      iframe HQ
      isplitl []; · ipureintro; simp
      isplitl []; · ipureintro; simp
      iright; ipureintro; exact ⟨hf, rfl⟩
    · simp only [causeInv, ↓reduceIte]
      icases Hcau with ⟨%hne, #Hca⟩
      wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hclo Hod HR]
      · inext; iexists children, cause, od, true
        simp only [↓reduceIte, named]
        iframe
        iframe #
        ipureintro; exact hne
      cases cause with
      | nil => exact absurd rfl hne
      | ok icause =>
      wp_auto
      iapply HΦ
      iright
      iexists (GoInterface.ok ierr)
      iframe HQ
      isplitl []; · ipureintro; simp
      isplitl []; · ipureintro; simp
      ileft
      iapply CtxErrs.sub_cause $$ Hs Hca

/-- **`Cause(ctx)` at any time**, for a context whose `Err()`, given `T`, returns `nil` or an error of
`X` (`errSpecX`): `nil`, one of `X`'s causes, or one of `X`'s errors (what `Err()` returned, if `ctx`'s
innermost `*cancelCtx` is not canceled yet: a context of another type may return its error before it
cancels it). -/
theorem wp_CauseX_of
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (T : IProp GF) (ctx : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ errSpecX X T ctx ∗ innerCancelCtxX X ctx s ∗ T }}
      (App (Val (@! context.Cause)) (Val #(interface.ok ctx)))
    {{ (e : GoInterface), RET #e; (⌜e = interface.nil⌝ ∨ X.err e ∨ X.cause e) ∗ T }} := by
  iintro %Φ ⟨#Hpkg, #HErr, #Hi, HT⟩ HΦ
  iunfold errSpecX at HErr
  iapply wp_Cause_core_of wp_Lock wp_Unlock X ctx s
    (fun err => iprop((⌜err = interface.nil⌝ ∨ X.err err) ∗ T)) false $$ [HT]
  · isplitl []; · iexact Hpkg
    isplitl []; · iexact Hi
    iintro %Φ' HΦ'
    iapply HErr $$ HT
    inext
    iintro %err He HT
    iapply HΦ' $$ [He HT] []
    · iframe
    · imodintro; iintro %h; cases h
  inext
  iintro %e (⟨%he, -, HT⟩ | ⟨%err, %herr, %he, ⟨He, HT⟩, Hr⟩)
  · iapply HΦ
    iframe HT
    ileft; ipureintro; exact he
  · iapply HΦ
    iframe HT
    iright
    icases Hr with (Hca | %hr)
    · iright; iexact Hca
    · ileft
      obtain ⟨-, hr⟩ := hr
      subst hr
      icases He with (%h | He)
      · exact absurd h herr
      · iexact He

/-- **`Cause(ctx)` once `ctx` is done**: one of `X`'s causes, not `nil`. -/
theorem wp_Cause_closed_of
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (T : IProp GF) (ctx : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isParentX X T ctx s ∗
        ContextClosed s.Done_gn ∗ T }}
      (App (Val (@! context.Cause)) (Val #(interface.ok ctx)))
    {{ (e : GoInterface), RET #e; ⌜e ≠ interface.nil⌝ ∗ X.cause e ∗ T }} := by
  iintro %Φ ⟨#Hpkg, #Hpar, #Hcl, HT⟩ HΦ
  iunfold isParentX at Hpar
  icases Hpar with ⟨-, -, #HErrDone, -, #Hi⟩
  iapply wp_Cause_core_of wp_Lock wp_Unlock X ctx s
    (fun err => iprop(⌜err ≠ interface.nil⌝ ∗ T)) true $$ [HT]
  · isplitl []; · iexact Hpkg
    isplitl []; · iexact Hi
    iintro %Φ' HΦ'
    iapply HErrDone $$ Hcl HT
    inext
    iintro %err %ht - HT
    iapply HΦ' $$ [HT] []
    · iframe HT
      ipureintro; intro h; subst h; exact ht
    · imodintro; iintro - -; iexact Hcl
  inext
  iintro %e (⟨-, %h, -⟩ | ⟨%err, -, %he, ⟨-, HT⟩, Hr⟩)
  · exact absurd rfl h
  · icases Hr with (Hca | %hr)
    · iapply HΦ
      iframe HT Hca
      ipureintro; exact he
    · cases hr.1

end wps

end context

end Perennial
