/-
The ghost steps of `internal/sync.Mutex`'s invariant (`lockGhost`, `Base.lean`): one per atomic
operation of `Lock`, `TryLock`, `lockSlow`, `Unlock` and `unlockSlow` that changes `state` or
`sema`, and the facts a goroutine learns from the tokens it holds when it reads `state`.
-/
module

public import Perennial.Proof.internal.sync.Base

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode OFE

namespace internal.sync

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.sync.Assumptions]

theorem W32_0_ne_1 : ¬ ((W32 0 : w32) = W32 1) := by decide

/-- Taking the mutex with a compare-and-swap from a free `state` `v` (`¬L`, `¬S`) to `v'` with
`L` (`Lock`'s fast path, `TryLock`, `lockSlow`): the lock token and `R`. A goroutine that holds
the woken token (`awoke`) clears `W` in the same step and gives the token back. -/
theorem step_acquire (γ : LockNames) (R : IProp GF) (v v' c : w32) (tr awoke : Bool)
    (hL : bL v = false) (hS : bS v = false) (hL' : bL v' = true) (hS' : bS v' = false)
    (hW' : bW v' = (bW v && !awoke)) :
    ⊢ lockGhost γ R v c tr -∗ (if awoke then tok γ.wk else iprop(True)) ==∗
      lockGhost γ R v' c tr ∗ tok γ.lk ∗ R := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩ Haw
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  cases tr
  case true => exact absurd (Htr1 rfl).1 (by simp [hS])
  simp only [hL, hL', hS, hS', Bool.false_eq_true, ↓reduceIte, and_true]
  icases Hlk with ⟨Htr2, Hlk, HR⟩
  cases awoke
  · simp only [Bool.not_false, Bool.and_true] at hW'
    simp only [hW', ↓reduceIte]
    imodintro
    try unfold named
    iframe
    ipureintro
    refine ⟨Hc01, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
  · simp only [Bool.not_true, Bool.and_false] at hW'
    cases hW : bW v
    · simp only [hW, Bool.false_eq_true, ↓reduceIte]
      iexfalso; iapply tok_excl γ.wk $$ Hwk Haw
    by_cases hc : c = W32 1
    · simp only [hc, ↓reduceIte]
      iexfalso; iapply tok_excl γ.wk $$ Hslot Haw
    simp only [hW, hW', hc, Bool.false_eq_true, ↓reduceIte]
    imodintro
    try unfold named
    iframe
    ipureintro
    refine ⟨Hc01, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- A spinning `lockSlow` sets `W` on a locked, non-starving `state` without `W`: the woken
token. -/
theorem step_set_woken (γ : LockNames) (R : IProp GF) (v v' c : w32) (tr : Bool)
    (hL : bL v = true) (hS : bS v = false) (hW : bW v = false)
    (hL' : bL v' = true) (hS' : bS v' = false) (hW' : bW v' = true) :
    ⊢ lockGhost γ R v c tr ==∗ lockGhost γ R v' c tr ∗ tok γ.wk := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  cases tr
  case true => exact absurd (Htr1 rfl).1 (by simp [hS])
  have hc : c ≠ W32 1 := fun h => by simp_all
  simp only [hL, hL', hS, hS', hW, hW', hc, Bool.false_eq_true, ↓reduceIte, false_and]
  icases Hlk with ⟨Htr2, _⟩
  imodintro
  try unfold named
  iframe
  ipureintro
  refine ⟨Hc01, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- A `lockSlow` that holds the woken token registers as a waiter on a locked, non-starving
`state` (it clears `W`, and may set `S`): it gives the woken token back. -/
theorem step_wait_awoke (γ : LockNames) (R : IProp GF) (v v' c : w32) (tr : Bool)
    (hL : bL v = true) (hL' : bL v' = true) (hW' : bW v' = false) :
    ⊢ lockGhost γ R v c tr -∗ tok γ.wk ==∗ lockGhost γ R v' c tr := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩ Haw
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  cases hW : bW v
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]
    iexfalso; iapply tok_excl γ.wk $$ Hwk Haw
  have hS : bS v = false := by
    cases h : bS v
    · rfl
    · simp_all
  cases tr
  case true => exact absurd (Htr1 rfl).1 (by simp [hS])
  by_cases hc : c = W32 1
  · simp only [hc, hS, ↓reduceIte, and_self]
    iexfalso; iapply tok_excl γ.wk $$ Hslot Haw
  simp only [hL, hL', hW', hc, Bool.false_eq_true, ↓reduceIte, false_and]
  icases Hlk with ⟨Htr2, _⟩
  imodintro
  try unfold named
  iframe
  ipureintro
  refine ⟨Hc01, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- Taking the semaphore's count (`runtime_SemacquireMutex`): in starvation mode the lock, handed
off (the transit flag and `R`, the lock token staying in the invariant), else the woken token. -/
theorem step_sem_take (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool)
    (hc : uint.nat c > 0) :
    ⊢ lockGhost γ R v c tr ==∗ lockGhost γ R v (c - W32 1) (bS v) ∗
      (if bS v then ownHandoff γ R else tok γ.wk) := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  have hc1 : c = W32 1 := by
    rcases Hc01 with h | h
    · subst h; simp [uint.nat] at hc
    · exact h
  subst hc1
  have hc0 : (W32 1 : w32) - W32 1 = W32 0 := by decide
  rw [hc0]
  cases tr
  case true => exact absurd (Htr1 rfl).2.2 (by decide)
  simp only [W32_0_ne_1, Bool.false_eq_true, ↓reduceIte, false_and, true_and]
  icases Hlk with ⟨Htr2, Hlk⟩
  cases hS : bS v
  · have hW : bW v = true := Hc1 rfl hS
    simp only [hW, Bool.false_eq_true, ↓reduceIte, and_self, true_and]
    imodintro
    try unfold named
    iframe
    ipureintro
    refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
  · have hL : bL v = false := HSc hS rfl
    simp only [hS, hL, Bool.false_eq_true, ↓reduceIte]
    icases Hlk with ⟨Hlk, HR⟩
    imod ghostVar_update_halves true γ.tr false false $$ Htr Htr2 with ⟨Htr, Htr2⟩
    imodintro
    unfold ownHandoff
    try unfold named
    iframe
    ipureintro
    refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- A goroutine in transit (half of the transit flag, `true`) knows `state` is starving, unlocked,
not woken, and the count `0`. -/
theorem handoff_facts (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) :
    ⊢ lockGhost γ R v c tr -∗ ghostVar γ.tr (1 : Qp).half true -∗
      ⌜tr = true ∧ bS v = true ∧ bL v = false ∧ bW v = false ∧ c = W32 0⌝ := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩ Hh
  icombine Htr Hh gives % ⟨_, heq⟩
  subst heq
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  obtain ⟨h1, h2, h3⟩ := Htr1 rfl
  ipureintro
  exact ⟨rfl, h1, h2, HSW h1, h3⟩

/-- A goroutine that holds the woken token knows `state` has `W` and not `S`. -/
theorem woken_facts (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) :
    ⊢ lockGhost γ R v c tr -∗ tok γ.wk -∗ ⌜bW v = true ∧ bS v = false⌝ ∗ lockGhost γ R v c tr ∗
      tok γ.wk := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩ Haw
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  cases hW : bW v
  · simp only [hW, Bool.false_eq_true, ↓reduceIte]
    iexfalso; iapply tok_excl γ.wk $$ Hwk Haw
  have hS : bS v = false := by
    cases h : bS v
    · rfl
    · simp_all
  try unfold named
  iframe
  ipureintro
  exact ⟨⟨rfl, hS⟩, Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩

/-- The handed-off goroutine's `AddInt32`: `state` becomes locked, without `W`, keeping `S` or
not, and it takes the lock token. -/
theorem step_handoff_add (γ : LockNames) (R : IProp GF) (v v' c : w32) (tr : Bool)
    (hL' : bL v' = true) (hW' : bW v' = false) :
    ⊢ lockGhost γ R v c tr -∗ ghostVar γ.tr (1 : Qp).half true ==∗
      lockGhost γ R v' c false ∗ tok γ.lk := by
  iintro Hg Hh
  ihave %Hf := handoff_facts γ R v c tr $$ Hg Hh
  obtain ⟨htr, hS, hL, hW, hc⟩ := Hf
  subst htr hc
  unfold lockGhost
  icases Hg with ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩
  simp only [hW, hW', hL', W32_0_ne_1, Bool.false_eq_true, ↓reduceIte, false_and]
  imod ghostVar_update_halves false γ.tr true true $$ Htr Hh with ⟨Htr, Hh⟩
  imodintro
  try unfold named
  iframe
  ipureintro
  refine ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- `Unlock`'s `AddInt32` of `-mutexLocked`, by the holder: `state` was locked; if it is not
starving, the lock goes back to the invariant, else it goes in transit (the unlocker keeps `R`
and half of the transit flag, `ownHandoff`). -/
theorem step_unlock (γ : LockNames) (R : IProp GF) (v v' c : w32) (tr : Bool)
    (hlo : lo v' = (lo v + 7) % 8) :
    ⊢ lockGhost γ R v c tr -∗ tok γ.lk -∗ R ==∗
      ⌜bL v = true ∧ bL v' = false ∧ bS v' = bS v⌝ ∗ lockGhost γ R v' c (bS v) ∗
      (if bS v then ownHandoff γ R else iprop(True)) := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩ Hown HR
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  cases tr
  case true =>
    simp only [↓reduceIte]
    iexfalso; iapply tok_excl γ.lk $$ Hlk Hown
  cases hL : bL v
  · simp only [hL, Bool.false_eq_true, ↓reduceIte]
    icases Hlk with ⟨_, Hlk, _⟩
    iexfalso; iapply tok_excl γ.lk $$ Hlk Hown
  have hr := lo_lt v
  have hl : lo v % 2 = 1 := by simpa [bL] using hL
  have hL' : bL v' = false := by simp only [bL, hlo, decide_eq_false_iff_not]; omega
  have hW' : bW v' = bW v := by simp only [bW, hlo, decide_eq_decide]; omega
  have hS' : bS v' = bS v := by simp only [bS, hlo, decide_eq_decide]; omega
  simp only [hL, hL', hW', hS', Bool.false_eq_true, ↓reduceIte]
  icases Hlk with ⟨Htr2, _⟩
  cases hS : bS v
  · simp only [hS, Bool.false_eq_true, ↓reduceIte]
    imodintro
    try unfold named
    iframe
    ipureintro
    refine ⟨by simp, Hc01, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
  · have hc : c = W32 0 := by
      rcases Hc01 with h | h
      · exact h
      · exact absurd (HSc hS h) (by simp [hL])
    subst hc
    simp only [hS, ↓reduceIte]
    imod ghostVar_update_halves true γ.tr false false $$ Htr Htr2 with ⟨Htr, Htr2⟩
    imodintro
    unfold ownHandoff
    try unfold named
    iframe
    ipureintro
    refine ⟨by simp, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- `unlockSlow`'s compare-and-swap that takes a waiter's place and sets `W` (on an unlocked,
non-starving `state` without `W`): the woken token. -/
theorem step_wake (γ : LockNames) (R : IProp GF) (v v' c : w32) (tr : Bool)
    (hL : bL v = false) (hS : bS v = false) (hW : bW v = false)
    (hL' : bL v' = false) (hS' : bS v' = false) (hW' : bW v' = true) :
    ⊢ lockGhost γ R v c tr ==∗ lockGhost γ R v' c tr ∗ tok γ.wk := by
  unfold lockGhost
  iintro ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  cases tr
  case true => exact absurd (Htr1 rfl).1 (by simp [hS])
  have hc : c ≠ W32 1 := fun h => by simp_all
  simp only [hL, hL', hS, hS', hW, hW', hc, Bool.false_eq_true, ↓reduceIte, false_and]
  imodintro
  try unfold named
  iframe
  ipureintro
  refine ⟨Hc01, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- `unlockSlow`'s `runtime_Semrelease` after `step_wake`: the woken token goes into the count. -/
theorem step_release_wake (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) :
    ⊢ lockGhost γ R v c tr -∗ tok γ.wk ==∗ lockGhost γ R v (c + W32 1) tr := by
  iintro Hg Haw
  ihave ⟨%Hf, Hg, Haw⟩ := woken_facts γ R v c tr $$ Hg Haw
  obtain ⟨hW, hS⟩ := Hf
  unfold lockGhost
  icases Hg with ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩
  obtain ⟨Hc01, HSW, Htr1, Htr0, HSc, Hc1⟩ := Hwf
  cases tr
  case true => exact absurd (Htr1 rfl).1 (by simp [hS])
  rcases Hc01 with hc | hc
  · subst hc
    have h1 : (W32 0 : w32) + W32 1 = W32 1 := by decide
    rw [h1]
    simp only [hS, hW, W32_0_ne_1, Bool.false_eq_true, ↓reduceIte, false_and, and_self]
    imodintro
    try unfold named
    iframe
    ipureintro
    refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all
  · subst hc
    simp only [hS, ↓reduceIte, and_self]
    iexfalso; iapply tok_excl γ.wk $$ Hslot Haw

/-- `unlockSlow`'s `runtime_Semrelease` in starvation mode: the handoff in transit goes into the
count, with the lock token and `R`. -/
theorem step_release_handoff (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) :
    ⊢ lockGhost γ R v c tr -∗ ownHandoff γ R ==∗ lockGhost γ R v (c + W32 1) false := by
  unfold ownHandoff
  iintro Hg ⟨Hh, HR⟩
  ihave %Hf := handoff_facts γ R v c tr $$ Hg Hh
  obtain ⟨htr, hS, hL, hW, hc⟩ := Hf
  subst htr hc
  unfold lockGhost
  icases Hg with ⟨Htr, %Hwf, Hwk, Hslot, Hlk⟩
  have h1 : (W32 0 : w32) + W32 1 = W32 1 := by decide
  rw [h1]
  simp only [hS, hL, hW, W32_0_ne_1, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    false_and, and_false, true_and]
  imod ghostVar_update_halves false γ.tr true true $$ Htr Hh with ⟨Htr, Hh⟩
  imodintro
  try unfold named
  iframe
  ipureintro
  refine ⟨Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp_all

/-- `Unlock`'s `AddInt32` of `-mutexLocked`. -/
theorem step_unlock_add (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) :
    ⊢ lockGhost γ R v c tr -∗ iprop(tok γ.lk ∗ R) ==∗
      ∃ tr', lockGhost γ R (v + W32 (-1)) c tr' ∗
        iprop(⌜bL (v + W32 (-1)) = false⌝ ∗
          (if bS (v + W32 (-1)) then ownHandoff γ R else iprop(True))) := by
  iintro Hg ⟨Hlk, HR⟩
  imod step_unlock γ R v (v + W32 (-1)) c tr (lo_addm1 v) $$ Hg Hlk HR with ⟨%Hf, Hg, Hh⟩
  obtain ⟨_, hL', hS'⟩ := Hf
  rw [hS']
  imodintro
  iexists (bS v)
  iframe
  ipureintro
  exact hL'

end steps

end internal.sync

end Perennial
