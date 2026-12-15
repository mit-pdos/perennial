/-
The proof of `internal/sync.(*Mutex).lockSlow`.
-/
module

public import Perennial.Spec.internal.sync.Mutex__lockSlow
public import Perennial.Spec.internal.sync.racyState
public import Perennial.Spec.internal.sync.runtime_canSpin
public import Perennial.Spec.internal.sync.runtime_doSpin
public import Perennial.Spec.internal.sync.runtime_nanotime
public import Perennial.Spec.internal.sync.throw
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

theorem internal.sync.Mutex.lockSlow.wp_proof
    (wp_racyState : internal.sync.racyState.spec (GF := GF) (hG := hG))
    (wp_CompareAndSwapInt32 : sync.atomic.CompareAndSwapInt32.spec (GF := GF) (hG := hG))
    (wp_AddInt32 : sync.atomic.AddInt32.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (wp_runtime_canSpin : internal.sync.runtime_canSpin.spec (GF := GF) (hG := hG))
    (wp_runtime_doSpin : internal.sync.runtime_doSpin.spec (GF := GF) (hG := hG))
    (wp_runtime_nanotime : internal.sync.runtime_nanotime.spec (GF := GF) (hG := hG))
    (wp_runtime_SemacquireMutex : internal.sync.runtime_SemacquireMutex.spec (GF := GF) (hG := hG))
    (wp_throw : internal.sync.throw.spec (GF := GF) (hG := hG)) :
    internal.sync.Mutex.lockSlow.spec (GF := GF) (hG := hG) := by
  intro γ m R
  wp_start as #His
  simp only [internal.sync.mutexLocked, internal.sync.mutexStarving, internal.sync.mutexWoken,
    internal.sync.mutexWaiterShift, internal.sync.starvationThresholdNs]
  wp_auto
  wp_apply wp_racyState γ m R $$ [$His] as %old0 Htriv
  iclear Htriv
  ihave HI : iprop(∃ (o : w32) (aw st : Bool) (it wst : w64),
      "old" ∷ old_ptr ↦ o ∗ "awoke" ∷ awoke_ptr ↦ aw ∗ "starving" ∷ starving_ptr ↦ st ∗
      "iter" ∷ iter_ptr ↦ it ∗ "waitStartTime" ∷ waitStartTime_ptr ↦ wst ∗
      "Haw" ∷ (if aw then tok γ.wk else iprop(True)) ∗ "%Hst" ∷ ⌜st = true → aw = true⌝)
    $$ [old awoke starving iter waitStartTime]
  · iexists old0, false, false, (W64 0), _
    iframe
    simp only [Bool.false_eq_true, ↓reduceIte]
    iframe
    ipureintro
    simp
  wp_for HI
  -- the spin test `old&(mutexLocked|mutexStarving) == mutexLocked && runtime_canSpin(iter)`
  wp_join (Q := fun v => iprop(⌜∃ b : Bool, v = #b ∧ (b = true → o &&& W32 5 = W32 1)⌝ ∗
      "iter" ∷ iter_ptr ↦ it))
    at (if: _ then _ else #false) with [iter] as ⟨%Hv, iter⟩
  · wp_if_destruct
    · wp_apply wp_runtime_canSpin as %b _
      iframe
      ipureintro; exact ⟨b, rfl, fun _ => Hif⟩
    · iframe
      ipureintro; exact ⟨false, rfl, fun h => by cases h⟩
  obtain ⟨b, hb, Hb⟩ := Hv
  subst hb
  wp_if_destruct
  · -- not spinning: compute `new`
    have hr := lo_lt o
    -- `if old&mutexStarving == 0 { new |= mutexLocked }`
    wp_join iprop(∃ n : w32, "new" ∷ new_ptr ↦ n ∗ "old" ∷ old_ptr ↦ o ∗
        "%Hn" ∷ ⌜lo n = if lo o < 4 then lo o - lo o % 2 + 1 else lo o⌝)
      at next with [new old] as ⟨%n1, new, old, %Hn1⟩
    · wp_if_destruct
      · have h4 := (test4 o).1 Hif
        wp_join_done
        iexists (o ||| W32 1); iframe; ipureintro
        rw [lo_or1]; simp [h4]
      · have h4 : ¬ lo o < 4 := fun h => Hif ((test4 o).2 h)
        wp_join_done
        iexists o; iframe; ipureintro; simp [h4]
    -- `if old&(mutexLocked|mutexStarving) != 0 { new += 1 << mutexWaiterShift }`
    wp_join iprop(∃ n : w32, "new" ∷ new_ptr ↦ n ∗ "old" ∷ old_ptr ↦ o ∗
        "%Hn" ∷ ⌜lo n = lo n1⌝)
      at next with [new old] as ⟨%n2, new, old, %Hn2⟩
    · wp_if_destruct
      · wp_join_done
        iexists n1; iframe; ipureintro; rfl
      · wp_join_done
        iexists (n1 + W32 8); iframe; ipureintro; exact lo_add8 n1
    -- `if starving && old&mutexLocked != 0 { new |= mutexStarving }`
    wp_join iprop(∃ n : w32, "new" ∷ new_ptr ↦ n ∗ "old" ∷ old_ptr ↦ o ∗
        "starving" ∷ starving_ptr ↦ st ∗
        "%Hn" ∷ ⌜lo n = if st = true ∧ lo o % 2 = 1 then lo n2 % 4 + 4 else lo n2⌝)
      at next with [new old starving] as ⟨%n3, new, old, starving, %Hn3⟩
    · cases st
      · wp_auto
        wp_join_done
        iexists n2; iframe; ipureintro; simp
      · wp_auto
        wp_if_destruct
        · have h1 := (test1 o).1 Hif
          wp_join_done
          iexists n2; iframe; ipureintro; simp; omega
        · have h1 : ¬ lo o % 2 = 0 := fun h => Hif ((test1 o).2 h)
          wp_join_done
          iexists (n2 ||| W32 4); iframe; ipureintro
          rw [lo_or4]; simp; omega
    -- `if awoke { if new&mutexWoken == 0 { throw(..) }; new &^= mutexWoken }`
    wp_join iprop(∃ n : w32, "new" ∷ new_ptr ↦ n ∗ "awoke" ∷ awoke_ptr ↦ aw ∗
        "%Hn" ∷ ⌜lo n = if aw = true then lo n3 - lo n3 / 2 % 2 * 2 else lo n3⌝)
      at next with [new awoke] as ⟨%n4, new, awoke, %Hn4⟩
    · cases aw
      · wp_auto
        wp_join_done
        iexists n3; iframe; ipureintro; simp
      · wp_auto
        wp_if_destruct
        · wp_apply wp_throw as Hf
          iexfalso; iexact Hf
        · wp_join_done
          iexists (n3 &&& ~~~W32 2); iframe; ipureintro
          rw [lo_andnot2]
    -- the compare-and-swap of `old` to `new`
    by_cases hfree : lo o % 2 = 0 ∧ lo o < 4
    · -- `old` is free: on success, the mutex is ours
      have e4 : lo n4 = (if aw = true then (lo o + 1) - (lo o + 1) / 2 % 2 * 2 else lo o + 1) := by
        have c1 : ¬ (st = true ∧ lo o % 2 = 1) := fun h => by omega
        rw [Hn4, Hn3, ite_eq_right c1, Hn2, Hn1, ite_eq_left_of_eq_true _ _ (eq_true hfree.2)]
        cases aw <;> simp <;> omega
      have Hstep : ∀ c tr, ⊢ lockGhost γ R o c tr -∗ (if aw then tok γ.wk else iprop(True)) ==∗
          lockGhost γ R n4 c tr ∗ iprop(tok γ.lk ∗ R) := by
        intro c tr
        iintro Hg Haw
        iapply step_acquire γ R o n4 c tr aw
          (by simp only [bL_eq, decide_eq_false_iff_not]; omega)
          (by simp only [bS_eq, decide_eq_false_iff_not]; omega)
          (by cases aw <;> simp only [bL_eq, e4, decide_eq_true_iff] <;> simp <;> omega)
          (by cases aw <;> simp only [bS_eq, e4, decide_eq_false_iff_not] <;> simp <;> omega)
          (by cases aw <;> simp only [bW_eq, e4] <;> simp <;> omega) $$ Hg Haw
      wp_apply_core wp_cas_state wp_CompareAndSwapInt32 γ m R o n4
        (if aw then tok γ.wk else iprop(True)) iprop(tok γ.lk ∗ R) Hstep $$ [] His Haw
      · iPkgInit
      iintro %b Hb2
      cases b
      · -- it failed: read `state` again and loop
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_apply wp_racyState γ m R $$ [$His] as %o2 Htriv
        iclear Htriv
        wp_for_post
        iframe
        iexists o2, aw, st, it, wst
        iframe
        ipureintro; exact Hst
      · -- it took the mutex
        simp only [↓reduceIte]
        icases Hb2 with ⟨Hlk, HR⟩
        wp_auto
        wp_if_destruct
        · wp_for_post
          iapply HΦ
          rw [ownLock_unseal]; unfold ownLockDef
          iframe
        · exfalso; exact Hif ((test5 o).2 hfree)
    · -- `old` is locked or starving: on success, wait on the semaphore
      have Hstep : ∀ c tr, ⊢ lockGhost γ R o c tr -∗ (if aw then tok γ.wk else iprop(True)) ==∗
          lockGhost γ R n4 c tr ∗ iprop(True) := by
        intro c tr
        iintro Hg Haw
        cases aw
        · have hst : st = false := by cases st <;> simp_all
          subst hst
          have e : lo n4 = lo o := by
            by_cases h4 : lo o < 4
            · simp [Hn4, Hn3, Hn2, Hn1, h4]; omega
            · simp [Hn4, Hn3, Hn2, Hn1, h4]
          rw [lockGhost_lo γ R e]
          iframe
        · simp only [↓reduceIte]
          ihave ⟨%Hf, Hg, Haw⟩ := woken_facts γ R o c tr $$ Hg Haw
          obtain ⟨hW, hS⟩ := Hf
          simp only [bW_eq, bS_eq, decide_eq_true_iff, decide_eq_false_iff_not] at hW hS
          have h3 : lo o = 3 := by omega
          have e : lo n4 = if st = true then 5 else 1 := by
            cases st <;> simp [Hn4, Hn3, Hn2, Hn1, h3]
          imod step_wait_awoke γ R o n4 c tr
            (by simp only [bL_eq, h3]; decide)
            (by cases st <;> simp only [bL_eq, e] <;> decide)
            (by cases st <;> simp only [bW_eq, e] <;> decide) $$ Hg Haw with Hg
          iframe
      wp_apply_core wp_cas_state wp_CompareAndSwapInt32 γ m R o n4
        (if aw then tok γ.wk else iprop(True)) iprop(True) Hstep $$ [] His Haw
      · iPkgInit
      iintro %b Hb2
      cases b
      · -- it failed: read `state` again and loop
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_auto
        wp_apply wp_racyState γ m R $$ [$His] as %o2 Htriv
        iclear Htriv
        wp_for_post
        iframe
        iexists o2, aw, st, it, wst
        iframe
        ipureintro; exact Hst
      · -- it registered as a waiter
        simp only [↓reduceIte]
        iclear Hb2
        wp_auto
        wp_if_destruct
        · exfalso; exact hfree ((test5 o).1 Hif)
        -- `if waitStartTime == 0 { waitStartTime = runtime_nanotime() }`
        wp_join iprop(∃ w : w64, "waitStartTime" ∷ waitStartTime_ptr ↦ w)
          at next with [waitStartTime] as ⟨%wst', waitStartTime⟩
        · wp_if_destruct
          · wp_apply wp_runtime_nanotime as %t _
            wp_join_done
          · wp_join_done
        wp_apply_core wp_sem_take wp_runtime_SemacquireMutex γ m R _ (W64 2) $$ [] His
        · iPkgInit
        iintro %bh Hw
        wp_auto
        -- `starving = starving || runtime_nanotime()-waitStartTime > starvationThresholdNs`
        wp_join (Q := fun v => iprop(⌜∃ b : Bool, v = #b⌝ ∗
            "waitStartTime" ∷ waitStartTime_ptr ↦ wst' ∗ "starving" ∷ starving_ptr ↦ st))
          at (if: _ then #true else _) with [waitStartTime starving]
          as ⟨%Hv2, waitStartTime, starving⟩
        · wp_if_destruct
          · wp_apply wp_runtime_nanotime as %t _
            iframe; ipureintro; exact ⟨_, rfl⟩
          · iframe; ipureintro; exact ⟨true, rfl⟩
        obtain ⟨st2, hst2⟩ := Hv2
        subst hst2
        wp_auto
        -- `old = atomic.LoadInt32(&m.state)` (the reference implementation's row 4)
        have Hfact : ∀ v c tr, ⊢ lockGhost γ R v c tr -∗
            (if bh then ownHandoff γ R else tok γ.wk) -∗
            ⌜(bh = true → lo v = 4) ∧ (bh = false → lo v / 2 % 2 = 1 ∧ lo v < 4)⌝ ∗
            lockGhost γ R v c tr ∗ (if bh then ownHandoff γ R else tok γ.wk) := by
          intro v c tr
          iintro Hg Hw
          cases bh
          · simp only [Bool.false_eq_true, ↓reduceIte]
            ihave ⟨%Hf, Hg, Hw⟩ := woken_facts γ R v c tr $$ Hg Hw
            obtain ⟨hW, hS⟩ := Hf
            simp only [bW_eq, bS_eq, decide_eq_true_iff, decide_eq_false_iff_not] at hW hS
            iframe
            ipureintro
            exact ⟨fun h => (by cases h), fun _ => ⟨hW, (by omega)⟩⟩
          · simp only [↓reduceIte]
            unfold ownHandoff
            icases Hw with ⟨Hh, HR⟩
            ihave %Hf := handoff_facts γ R v c tr $$ Hg Hh
            obtain ⟨_, hS, hL, hW, _⟩ := Hf
            simp only [bW_eq, bS_eq, bL_eq, decide_eq_true_iff, decide_eq_false_iff_not] at hW hS hL
            have := lo_lt v
            iframe
            ipureintro
            exact ⟨fun _ => (by omega), fun h => (by cases h)⟩
        wp_apply_core wp_load_state wp_LoadInt32 γ m R (if bh then ownHandoff γ R else tok γ.wk)
          (fun v => (bh = true → lo v = 4) ∧ (bh = false → lo v / 2 % 2 = 1 ∧ lo v < 4))
          Hfact $$ [] His Hw
        · iPkgInit
        iintro %v %HF Hw
        wp_auto
        have hv8 := lo_lt v
        wp_if_destruct
        · -- not starving: woken, so try again with `awoke`
          have h4 := (test4 v).1 Hif
          cases bh
          · simp only [Bool.false_eq_true, ↓reduceIte]
            wp_for_post
            iframe
            iexists v, true, st2, (W64 0), wst'
            simp only [↓reduceIte]
            iframe
            ipureintro; simp
          · exfalso; have := HF.1 rfl; omega
        · -- starving: the mutex was handed off to us
          have h4 : ¬ lo v < 4 := fun h => Hif ((test4 v).2 h)
          cases bh
          · exfalso; have := (HF.2 rfl).2; omega
          have hv4 : lo v = 4 := HF.1 rfl
          simp only [↓reduceIte]
          unfold ownHandoff
          icases Hw with ⟨Hh, HR⟩
          -- the check `old&(mutexLocked|mutexWoken) != 0 || old>>mutexWaiterShift == 0`
          wp_if_destruct
          · wp_if_destruct
            · wp_apply wp_throw as Hf
              iexfalso; iexact Hf
            · -- `delta`, then `atomic.AddInt32(&m.state, delta)`
              wp_join iprop(∃ d : w32, "delta" ∷ delta_ptr ↦ d ∗ "starving" ∷ starving_ptr ↦ st2 ∗
                  "old" ∷ old_ptr ↦ v ∗ "%Hd" ∷ ⌜d = W32 (-7) ∨ d = W32 (-7) - W32 4⌝)
                at next with [delta starving old] as ⟨%d, delta, starving, old, %Hd⟩
              · cases st2
                · wp_auto
                  wp_join_done
                  iexists (W32 (-7) - W32 4); iframe; ipureintro; right; rfl
                · wp_auto
                  wp_if_destruct
                  · wp_join_done
                    iexists (W32 (-7) - W32 4); iframe; ipureintro; right; rfl
                  · wp_join_done
                    iexists (W32 (-7)); iframe; ipureintro; left; rfl
              have HstepA : ∀ v' c tr, ⊢ lockGhost γ R v' c tr -∗
                  ghostVar γ.tr (1 : Qp).half true ==∗
                  ∃ tr', lockGhost γ R (v' + d) c tr' ∗ tok γ.lk := by
                intro v' c tr
                iintro Hg Hh
                ihave %Hf := handoff_facts γ R v' c tr $$ Hg Hh
                obtain ⟨_, hS, hL, hW, _⟩ := Hf
                simp only [bW_eq, bS_eq, bL_eq, decide_eq_true_iff, decide_eq_false_iff_not] at hW hS hL
                have h4' : lo v' = 4 := by have := lo_lt v'; omega
                have e : lo (v' + d) = 5 ∨ lo (v' + d) = 1 := by
                  rcases Hd with rfl | rfl
                  · left; rw [lo_addm7]; omega
                  · right; rw [lo_addm11]; omega
                imod step_handoff_add γ R v' (v' + d) c tr
                  (by rcases e with e | e <;> simp only [bL_eq, e] <;> decide)
                  (by rcases e with e | e <;> simp only [bW_eq, e] <;> decide) $$ Hg Hh with ⟨Hg, Hlk⟩
                imodintro
                iexists false
                iframe
              wp_apply_core wp_add_state wp_AddInt32 γ m R d (ghostVar γ.tr (1 : Qp).half true)
                (fun _ => tok γ.lk) HstepA $$ [] His [Hh]
              · iPkgInit
              · iframe
              iintro %w Hlk
              wp_auto
              wp_for_post
              iapply HΦ
              rw [ownLock_unseal]; unfold ownLockDef
              iframe
          · exfalso
            exact Hif ((test3 v).2 (by omega))
  · -- spinning: try to set `mutexWoken`, then spin
    have h51 := (test5_1 o).1 (Hb rfl)
    wp_join iprop(∃ aw' : Bool, "awoke" ∷ awoke_ptr ↦ aw' ∗
        "Haw" ∷ (if aw' then tok γ.wk else iprop(True)) ∗ "%Hst" ∷ ⌜st = true → aw' = true⌝ ∗
        "old" ∷ old_ptr ↦ o ∗ "m" ∷ m_ptr ↦ m)
      at next with [awoke Haw old m] as ⟨%aw', awoke, Haw, %Hst', old, m⟩
    · cases aw
      · wp_auto
        wp_if_destruct
        · -- `mutexWoken` is clear
          have h2 := (test2 o).1 Hif
          wp_if_destruct
          · -- no waiter
            wp_join_done
            iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe; ipureintro; simpa using Hst
          · -- set `mutexWoken`
            have hn : lo (o ||| W32 2) = lo o + 2 := by rw [lo_or2]; omega
            have Hstep : ∀ c tr, ⊢ lockGhost γ R o c tr -∗ iprop(True) ==∗
                lockGhost γ R (o ||| W32 2) c tr ∗ tok γ.wk := by
              intro c tr
              iintro Hg _
              iapply step_set_woken γ R o (o ||| W32 2) c tr
                (by simp only [bL_eq, decide_eq_true_iff]; omega)
                (by simp only [bS_eq, decide_eq_false_iff_not]; omega)
                (by simp only [bW_eq, decide_eq_false_iff_not]; omega)
                (by simp only [bL_eq, hn, decide_eq_true_iff]; omega)
                (by simp only [bS_eq, hn, decide_eq_false_iff_not]; omega)
                (by simp only [bW_eq, hn, decide_eq_true_iff]; omega) $$ Hg
            wp_apply_core wp_cas_state wp_CompareAndSwapInt32 γ m R o (o ||| W32 2)
              iprop(True) (tok γ.wk) Hstep $$ [] His []
            · iPkgInit
            iintro %b Hb2
            cases b
            · wp_auto
              wp_join_done
              iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe; ipureintro; simpa using Hst
            · wp_auto
              wp_join_done
              iexists true; iframe; ipureintro; simp
        · -- `mutexWoken` is set
          wp_join_done
          iexists false; simp only [Bool.false_eq_true, ↓reduceIte]; iframe; ipureintro; simpa using Hst
      · wp_auto
        wp_join_done
        iexists true; iframe; ipureintro; simp
    wp_apply wp_runtime_doSpin
    wp_apply wp_racyState γ m R $$ [$His] as %o2 Htriv
    iclear Htriv
    wp_for_post
    iframe
    iexists o2, aw', st, (it + W64 1), wst
    iframe
    ipureintro; exact Hst'

end proof

end Perennial
