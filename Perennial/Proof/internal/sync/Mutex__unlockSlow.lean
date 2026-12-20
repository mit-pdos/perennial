/-
The proof of `internal/sync.(*Mutex).unlockSlow`.
-/
module

public import Perennial.Spec.internal.sync.Mutex__unlockSlow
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

theorem internal.sync.Mutex.unlockSlow.wp_proof
    (wp_racyState : internal.sync.racyState.spec (GF := GF) (hG := hG))
    (wp_CompareAndSwapInt32 : sync.atomic.CompareAndSwapInt32.spec (GF := GF) (hG := hG))
    (wp_runtime_Semrelease : internal.sync.runtime_Semrelease.spec (GF := GF) (hG := hG)) :
    internal.sync.Mutex.unlockSlow.spec (GF := GF) (hG := hG) := by
  intro γ m R new
  wp_start as ⟨#His, %hL, Hh⟩
  simp only [internal.sync.mutexLocked, internal.sync.mutexStarving, internal.sync.mutexWoken,
    internal.sync.mutexWaiterShift]
  wp_auto
  wp_if_destruct
  · -- `new` has no `mutexLocked`: no `fatal`
    exfalso
    have h1 := (test1 (new + W32 1)).1 Hif
    rw [lo_add, show lo (W32 1) = 1 by decide] at h1
    simp only [bL_eq, decide_eq_false_iff_not] at hL
    have := lo_lt new
    omega
  wp_if_destruct
  · -- not starving: wake a waiter if one is there and no one else will
    have h4 : lo new < 4 := (test4 new).1 Hif
    have hS : bS new = false := by simp only [bS_eq, decide_eq_false_iff_not]; omega
    simp only [hS, Bool.false_eq_true, ↓reduceIte]
    iclear Hh
    ihave HI : iprop(∃ (o n : w32), "old" ∷ old_ptr ↦ o ∗ "new" ∷ new_ptr ↦ n) $$ [old new]
    · iexists _, _; iframe
    wp_for HI
    wp_if_destruct
    · -- no waiter
      wp_for_post
      iapply HΦ
      itrivial
    wp_if_destruct
    · -- the waiter's place, with the compare-and-swap
      have h7 : lo o = 0 := by
        have := (and_eq_iff' o (W32 7) (W32 0) (by decide)).1 (by simpa using Hif)
        rw [show (W32 7 : w32).toNat = 7 from rfl, show (W32 0 : w32).toNat = 0 from rfl,
          (r_bits _ (lo_lt o)).2.2.2.2.2.1] at this
        exact this
      have hn : lo ((o - W32 8) ||| W32 2) = 2 := by rw [lo_or2, lo_sub8]; omega
      have Hstep : ∀ c tr, ⊢ lockGhost γ R o c tr -∗ iprop(True) ==∗
          lockGhost γ R ((o - W32 8) ||| W32 2) c tr ∗ tok γ.wk := by
        intro c tr
        iintro Hg _
        iapply step_wake γ R o ((o - W32 8) ||| W32 2) c tr
          (by simp only [bL_eq, h7]; decide) (by simp only [bS_eq, h7]; decide)
          (by simp only [bW_eq, h7]; decide) (by simp only [bL_eq, hn]; decide)
          (by simp only [bS_eq, hn]; decide) (by simp only [bW_eq, hn]; decide) $$ Hg
      wp_apply_core wp_cas_state wp_CompareAndSwapInt32 γ m R o ((o - W32 8) ||| W32 2)
        iprop(True) (tok γ.wk) Hstep $$ [] His []
      · iPkgInit
      iintro %b Hb
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_apply wp_racyState γ m R $$ [$His] as %o' _
        wp_for_post
        iframe
        iexists o', ((o - W32 8) ||| W32 2)
        iframe
      · simp only [↓reduceIte]
        wp_auto
        wp_apply_core wp_sem_release wp_runtime_Semrelease γ m R false (W64 2) (tok γ.wk)
          (fun v c tr => by
            iintro Hg Hw
            imod step_release_wake γ R v c tr $$ Hg Hw with Hg
            imodintro
            iexists tr
            iexact Hg) $$ [] His Hb
        · iPkgInit
        wp_auto
        wp_for_post
        iapply HΦ
        itrivial
    · -- someone else wakes one
      wp_for_post
      iapply HΦ
      itrivial
  · -- starving: hand the mutex off
    have h4 : ¬ lo new < 4 := fun h => Hif ((test4 new).2 h)
    have hS : bS new = true := by simp only [bS_eq, decide_eq_true_iff]; omega
    simp only [hS, ↓reduceIte]
    wp_apply_core wp_sem_release wp_runtime_Semrelease γ m R true (W64 2) (ownHandoff γ R)
      (fun v c tr => by
        iintro Hg Hw
        imod step_release_handoff γ R v c tr $$ Hg Hw with Hg
        imodintro
        iexists false
        iexact Hg) $$ [] His Hh
    · iPkgInit
    wp_auto
    iapply HΦ
    itrivial

end proof

end Perennial
