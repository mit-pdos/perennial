/-
The proof of `internal/sync.(*Mutex).TryLock`.
-/
module

public import Perennial.Spec.internal.sync.Mutex__TryLock
public import Perennial.Spec.internal.sync.racyState
public import Perennial.Proof.internal.sync.StateOps

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.sync.Assumptions]

open internal.sync

theorem internal.sync.Mutex.TryLock.wp_proof
    (wp_racyState : internal.sync.racyState.spec (GF := GF) (hG := hG))
    (wp_CompareAndSwapInt32 : sync.atomic.CompareAndSwapInt32.spec (GF := GF) (hG := hG)) :
    internal.sync.Mutex.TryLock.spec (GF := GF) (hG := hG) := by
  intro γ m R
  wp_start as #His
  simp only [internal.sync.mutexLocked]
  wp_auto
  wp_apply wp_racyState γ m R $$ [$His] as %old _
  wp_if_destruct
  · -- `old` is free: try to take it
    have h5 : lo old % 2 = 0 ∧ lo old < 4 := (test5 old).1 (by first | exact Hif | simpa using Hif)
    have hr := lo_lt old
    have Hstep : ∀ c tr, ⊢ lockGhost γ R old c tr -∗ iprop(True) ==∗
        lockGhost γ R (old ||| W32 1) c tr ∗ iprop(ownLock γ m ∗ R) := by
      intro c tr
      iintro Hg _
      imod step_acquire γ R old (old ||| W32 1) c tr false
        (by simp only [bL_eq, decide_eq_false_iff_not]; omega)
        (by simp only [bS_eq, decide_eq_false_iff_not]; omega)
        (by simp only [bL_eq, lo_or1, decide_eq_true_iff]; omega)
        (by simp only [bS_eq, lo_or1, decide_eq_false_iff_not]; omega)
        (by simp only [bW_eq, lo_or1, Bool.not_false, Bool.and_true, decide_eq_decide]; omega)
        $$ Hg [] with ⟨Hg, Hlk, HR⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      imodintro
      rw [ownLock_unseal]; unfold ownLockDef
      iframe
    wp_apply_core wp_cas_state wp_CompareAndSwapInt32 γ m R old (old ||| W32 1) iprop(True)
      iprop(ownLock γ m ∗ R) Hstep $$ [] His []
    · iPkgInit
    iintro %b Hb
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      simp only [Bool.false_eq_true, ↓reduceIte]
      itrivial
    · simp only [↓reduceIte]
      wp_auto
      iapply HΦ
      simp only [↓reduceIte]
      iexact Hb
  · -- `old` is locked or starving
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial

end proof

end Perennial
