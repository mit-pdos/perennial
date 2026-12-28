/-
The proof of `context.removeChild`.
-/
module

public import Perennial.Spec.context.removeChild
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.context.parentCancelCtx
public import Perennial.Spec.sync.atomic.Value__Load
public import Perennial.Proof.context.BackgroundCtx
public import Perennial.Proof.context.ForeignParent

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

theorem context.removeChild.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_parentCancelCtx : context.parentCancelCtx.spec (GF := GF) (hG := hG)) :
    context.removeChild.spec (GF := GF) (hG := hG) :=
  fun parent child [SafeMapKey (GF := GF) context.canceler.ty child] => by
  wp_start as #Hpar
  unfold isParentCtx
  ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  -- what `parentCancelCtx` returns, for a parent of either other kind
  ihave #Hpar' : (nilDoneCtx parent ∨ ∃ (X : CtxErrs GF) (P : IProp GF),
      ⌜parent.ty ≠ context.stopCtx.ty⌝ ∗
      □ (∀ Φ : val → IProp GF, ▷ (∀ (p : Loc) (ok : Bool), parentFoundX X P p ok -∗ Φ (PairV #p #ok)) -∗
        WP (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok parent))) {{ Φ }})) $$ []
  · icases Hpar with (#Hnd | ⟨%X, %T, %s, #Hctx⟩ | ⟨%X, %s, #Hctx⟩)
    · ileft; iexact Hnd
    · iright
      iexists X, s.PDone
      isplitl []
      · iunfold isParentX at Hctx
        icases Hctx with ⟨-, -, -, %h, -⟩
        ipureintro; exact h
      imodintro
      iintro %Φ HΦ
      iapply wp_parentCancelCtx X T parent s $$ [$Hpkg $Hctx]
      inext
      iintro %p %ok Hp
      iapply HΦ
      cases ok
      · simp only [parentFoundX, Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [parentFoundX, ↓reduceIte]
        icases Hp with ⟨%Pp, %Xp, #Hp⟩
        iexists s.Done_gn, Pp, Xp
        iexact Hp
    · iright
      iexists X, s.PDone
      isplitl []
      · iunfold isForeignParentX at Hctx
        icases Hctx with ⟨-, -, -, -, %h, -⟩
        ipureintro; exact h.1
      imodintro
      iintro %Φ HΦ
      iapply wp_parentCancelCtx_foreign_of wp_VLoad X parent s $$ [$Hpkg $Hctx] HΦ
  iclear Hpar
  icases Hpar' with (#Hnd | ⟨%X, %P, %hne, #Hpcc⟩)
  · ihave %hne : ⌜parent.ty ≠ context.stopCtx.ty⌝ $$ [Hnd]
    · unfold nilDoneCtx
      icases Hnd with ⟨%h, -⟩
      ipureintro; exact h
    wp_auto
    simp only [hne, ↓reduceIte, _root_.decide_false]
    wp_auto
    wp_apply wp_parentCancelCtx_nilDone parent $$ [$Hnd]
    iapply HΦ; itrivial
  · wp_auto
    simp only [hne, ↓reduceIte, _root_.decide_false]
    wp_auto
    wp_apply Hpcc as %p %ok Hp
    unfold parentFoundX
    cases ok
    · wp_auto
      iapply HΦ; itrivial
    · simp only [↓reduceIte]
      icases Hp with ⟨%γp, %Pp, %Xp, #Hp, -, -⟩
      iunfold isCancelCtxOfX at Hp
      icases Hp with ⟨%R, #Hp⟩
      iunfold isCancelCtxOfRX at Hp
      iNamed Hp
      wp_auto
      icases Hmu with ⟨%γm, #Hmu⟩
      wp_apply wp_Lock $$ [$Hmu] as ⟨Hlocked, Hlk⟩
      unfold cancelCtxLockInv
      icases Hlk with ⟨%children, %cause, %od, %closed, Hchildren, Hcause, #Hcau, Hcl, Hod, HR⟩
      wp_auto
      by_cases hnil : children = map.nil
      · rw [show decide (children = map.nil) = true from decide_eq_true hnil]
        wp_auto
        wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hcl Hod HR]
        · inext; iexists children, cause, od, closed; iframe; iframe #
        iapply HΦ; itrivial
      · rw [show decide (children = map.nil) = false from decide_eq_false hnil]
        cases closed
        · simp only [Bool.false_eq_true, ↓reduceIte]
          icases Hcl with ⟨Hcg, Hch⟩
          unfold childrenInv
          icases Hch with (%h | ⟨%M, HM, #Hspecs⟩)
          · exact absurd h hnil
          wp_auto
          wp_apply wp_mapDelete $$ [$HM] as HM
          wp_apply wp_Unlock $$ [$Hmu $Hlocked Hchildren Hcause Hcg HM Hod HR]
          · inext; iexists children, cause, od, false; simp only [Bool.false_eq_true, ↓reduceIte]
            iframe
            simp only [named]
            iframe Hcau
            iframe Hcg
            iright
            iexists _
            iframe HM
            imodintro
            iintro %k %u %hk
            iapply Hspecs $$ %k %u
            ipureintro
            rw [GMap.lookup_delete_iff] at hk
            split at hk
            · cases hk
            · exact hk
          iapply HΦ; itrivial
        · simp only [↓reduceIte]
          icases Hcl with ⟨-, %h⟩
          exact absurd h hnil

end proof

end Perennial
