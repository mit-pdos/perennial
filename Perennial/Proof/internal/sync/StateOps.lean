/-
The atomic operations of `internal/sync.Mutex` on its `state` and `sema` fields, over its
invariant (`isLock`): each opens the invariant at its linearization point and applies a ghost
step (`Steps.lean`) given as a hypothesis.
-/
module

public import Perennial.Proof.internal.sync.Steps
public import Perennial.Spec.sync.atomic.CompareAndSwapInt32
public import Perennial.Spec.sync.atomic.AddInt32
public import Perennial.Spec.sync.atomic.LoadInt32
public import Perennial.Spec.internal.sync.runtime_SemacquireMutex
public import Perennial.Spec.internal.sync.runtime_Semrelease

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSimpArgs false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode OFE

namespace internal.sync

section ops
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.sync.Assumptions]

/-- `CompareAndSwapInt32(&m.state, old, new)`: on success the ghost step `Hstep` from `P` to `Q`
runs; on failure `P` comes back. -/
theorem wp_cas_state
    (wp_CompareAndSwapInt32 : sync.atomic.CompareAndSwapInt32.spec (GF := GF) (hG := hG))
    (γ : LockNames) (m : Loc) (R : IProp GF) (old new : w32) (P Q : IProp GF)
    (Hstep : ∀ c tr, ⊢ lockGhost γ R old c tr -∗ P ==∗ lockGhost γ R new c tr ∗ Q)
    (Φ : val → IProp GF) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic -∗ isLock γ m R -∗ P -∗
      (∀ b : Bool, (if b then Q else P) -∗ Φ #b) -∗
      WP (App (App (App (Val (@! sync.atomic.CompareAndSwapInt32))
        (Val #(structFieldRef internal.sync.Mutex go!"state" m))) (Val #old)) (Val #new))
        {{ Φ }} := by
  iintro #Hpkg #His HP HΦ
  rw [isLock_unseal]; unfold isLockDef
  iNamed His
  wp_apply_core wp_CompareAndSwapInt32 $$ [] [-]
  · iexact Hpkg
  iinv Hinv with Hi Hclose
  icases Hi with ⟨%v, %c, %tr, >Hs, >Hc, Hg⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists v, (DFrac.own 1)
  iframe Hs
  isplitr
  · ipureintro; split <;> rfl
  iintro Hs
  by_cases hv : v = old
  · subst hv
    simp only [↓reduceIte, decide_true]
    imod Hmask with _
    imod Hstep c tr $$ Hg HP with ⟨Hg, HQ⟩
    imod Hclose $$ [Hs Hc Hg] with _
    · inext; iexists new, c, tr; iframe
    imodintro
    iapply HΦ
    simp only [↓reduceIte]
    iexact HQ
  · simp only [hv, ↓reduceIte, decide_false]
    imod Hmask with _
    imod Hclose $$ [Hs Hc Hg] with _
    · inext; iexists v, c, tr; iframe
    imodintro
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact HP

/-- `AddInt32(&m.state, d)`: the ghost step `Hstep` from `P` to `Q` of the new value runs (`P`
may be under a later: the step strips it). -/
theorem wp_add_state
    (wp_AddInt32 : sync.atomic.AddInt32.spec (GF := GF) (hG := hG))
    (γ : LockNames) (m : Loc) (R : IProp GF) (d : w32) (P : IProp GF) (Q : w32 → IProp GF)
    (Hstep : ∀ v c tr, ⊢ lockGhost γ R v c tr -∗ P ==∗
      ∃ tr', lockGhost γ R (v + d) c tr' ∗ Q (v + d))
    (Φ : val → IProp GF) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic -∗ isLock γ m R -∗ ▷ P -∗
      (∀ w : w32, Q w -∗ Φ #w) -∗
      WP (App (App (Val (@! sync.atomic.AddInt32))
        (Val #(structFieldRef internal.sync.Mutex go!"state" m))) (Val #d)) {{ Φ }} := by
  iintro #Hpkg #His HP HΦ
  rw [isLock_unseal]; unfold isLockDef
  iNamed His
  wp_apply_core wp_AddInt32 $$ [] [-]
  · iexact Hpkg
  iinv Hinv with Hi Hclose
  icases Hi with ⟨%v, %c, %tr, >Hs, >Hc, Hg⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists v
  iframe Hs
  iintro Hs
  imod Hmask with _
  imod Hstep v c tr $$ Hg HP with ⟨%tr', Hg, HQ⟩
  imod Hclose $$ [Hs Hc Hg] with _
  · inext; iexists (v + d), c, tr'; iframe
  imodintro
  iapply HΦ $$ HQ

/-- `LoadInt32(&m.state)`: the value read satisfies what `P` tells about `state` (`Hfact`). -/
theorem wp_load_state
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG))
    (γ : LockNames) (m : Loc) (R : IProp GF) (P : IProp GF) (F : w32 → Prop)
    (Hfact : ∀ v c tr, ⊢ lockGhost γ R v c tr -∗ P -∗ ⌜F v⌝ ∗ lockGhost γ R v c tr ∗ P)
    (Φ : val → IProp GF) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic -∗ isLock γ m R -∗ P -∗
      (∀ v : w32, ⌜F v⌝ -∗ P -∗ Φ #v) -∗
      WP (App (Val (@! sync.atomic.LoadInt32))
        (Val #(structFieldRef internal.sync.Mutex go!"state" m))) {{ Φ }} := by
  iintro #Hpkg #His HP HΦ
  rw [isLock_unseal]; unfold isLockDef
  iNamed His
  wp_apply_core wp_LoadInt32 $$ [] [-]
  · iexact Hpkg
  iinv Hinv with Hi Hclose
  icases Hi with ⟨%v, %c, %tr, >Hs, >Hc, Hg⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists v
  iframe Hs
  iintro Hs
  imod Hmask with _
  icases Hfact v c tr $$ Hg HP with ⟨%HF, Hg, HP⟩
  imod Hclose $$ [Hs Hc Hg] with _
  · inext; iexists v, c, tr; iframe
  imodintro
  iapply HΦ $$ %v %HF HP

/-- `runtime_SemacquireMutex(&m.sema, ..)`: the goroutine takes the count, and with it the lock
handed off (starvation mode) or the woken token (`step_sem_take`). -/
theorem wp_sem_take
    (wp_runtime_SemacquireMutex : internal.sync.runtime_SemacquireMutex.spec (GF := GF) (hG := hG))
    (γ : LockNames) (m : Loc) (R : IProp GF) (lifo : Bool) (skip : w64)
    (Φ : val → IProp GF) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.internal.sync -∗ isLock γ m R -∗
      (∀ b : Bool, (if b then ownHandoff γ R else tok γ.wk) -∗ Φ #()) -∗
      WP (App (App (App (Val (@! internal.sync.runtime_SemacquireMutex))
        (Val #(structFieldRef internal.sync.Mutex go!"sema" m))) (Val #lifo)) (Val #skip))
        {{ Φ }} := by
  iintro #Hpkg #His HΦ
  rw [isLock_unseal]; unfold isLockDef
  iNamed His
  wp_apply_core wp_runtime_SemacquireMutex $$ [] [-]
  · iframe #
  iinv Hinv with Hi Hclose
  icases Hi with ⟨%v, %c, %tr, >Hs, >Hc, Hg⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists c
  iframe Hc
  iintro %hc Hc
  imod Hmask with _
  imod step_sem_take γ R v c tr hc $$ Hg with ⟨Hg, Hw⟩
  imod Hclose $$ [Hs Hc Hg] with _
  · inext; iexists v, (c - W32 1), (bS v); iframe
  imodintro
  iapply HΦ $$ Hw

/-- `runtime_Semrelease(&m.sema, ..)`: the goroutine gives `P` to the count (`Hstep`). -/
theorem wp_sem_release
    (wp_runtime_Semrelease : internal.sync.runtime_Semrelease.spec (GF := GF) (hG := hG))
    (γ : LockNames) (m : Loc) (R : IProp GF) (handoff : Bool) (skip : w64) (P : IProp GF)
    (Hstep : ∀ v c tr, ⊢ lockGhost γ R v c tr -∗ P ==∗ ∃ tr', lockGhost γ R v (c + W32 1) tr')
    (Φ : val → IProp GF) :
    ⊢ isPkgInit (PROP := IProp GF) pkg_id.internal.sync -∗ isLock γ m R -∗ P -∗ Φ #() -∗
      WP (App (App (App (Val (@! internal.sync.runtime_Semrelease))
        (Val #(structFieldRef internal.sync.Mutex go!"sema" m))) (Val #handoff)) (Val #skip))
        {{ Φ }} := by
  iintro #Hpkg #His HP HΦ
  rw [isLock_unseal]; unfold isLockDef
  iNamed His
  wp_apply_core wp_runtime_Semrelease $$ [] [-]
  · iframe #
  iinv Hinv with Hi Hclose
  icases Hi with ⟨%v, %c, %tr, >Hs, >Hc, Hg⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists c
  iframe Hc
  iintro Hc
  imod Hmask with _
  imod Hstep v c tr $$ Hg HP with ⟨%tr', Hg⟩
  imod Hclose $$ [Hs Hc Hg] with _
  · inext; iexists v, (c + W32 1), tr'; iframe
  imodintro
  iexact HΦ

end ops

end internal.sync

end Perennial
