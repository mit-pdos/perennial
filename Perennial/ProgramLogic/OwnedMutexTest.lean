/-
Locking a `sync.Mutex` or `sync.RWMutex` no other thread can reach (regression test for
`Perennial/Proof/sync/MutexOwned.lean`, `RWMutexOwned.lean`).

A constructor that locks its object's mutex before sharing it: `m.Lock()` on the zero `Mutex`,
then the held mutex becomes a shared lock with an invariant `R`, held (`sync.init_Mutex_locked`);
and `Lock`/`Unlock`, `RLock`/`RUnlock` on an owned `RWMutex`, which ends unlocked again.
-/
module

public import Perennial.Proof.sync.RWMutexOwned

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial
namespace OwnedMutexTest

open Iris Iris.BI Iris.ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

/-- `m.Lock()` on an owned zero `Mutex`, then shared with invariant `R`, held. -/
theorem lock_then_share (m : Loc) (R : IProp GF) (Φ : val → IProp GF) :
    typedPointsto m (zero_val sync.Mutex) (DFrac.own 1) ∗
      (∀ γ, sync.isMutex γ m R -∗ sync.ownMutex γ m -∗ Φ #()) ⊢
      WP (App (Val (m @!! go.GoType.PointerType sync.Mutex.ty @!! go!"Lock")) (Val #()))
        {{ v, |={⊤}=> Φ v }} := by
  iintro ⟨Hm, H⟩
  wp_apply sync.wp_Mutex_Lock_owned $$ Hm as Hm
  imod sync.init_Mutex_locked R ⊤ m $$ Hm with ⟨%γ, #Hmu, Hown⟩
  iapply H $$ Hmu Hown

/-- `rw.Lock()` then `rw.Unlock()` on an owned `RWMutex`: unlocked again. -/
theorem rw_lock_unlock (hAdd : sync.atomic.Int32.Add.spec (GF := GF) (hG := hG)) (rw : Loc)
    (Φ : val → IProp GF) :
    isPkgInit pkg_id.sync ∗ rw ↦ sync.rwMutexZero ∗ (rw ↦ sync.rwMutexZero -∗ Φ #()) ⊢
      WP (App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"Lock")) (Val #()) ;;
        App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"Unlock")) (Val #()))
        {{ Φ }} := by
  iintro ⟨#Hinit, Hrw, H⟩
  wp_apply sync.wp_RWMutex_Lock_owned hAdd rw $$ [$Hrw] as Hrw
  wp_apply sync.wp_RWMutex_Unlock_owned hAdd rw $$ [$Hrw] as Hrw
  iapply H $$ Hrw

/-- `rw.RLock()` then `rw.RUnlock()` on an owned `RWMutex`: unlocked again. -/
theorem rw_rlock_runlock (hAdd : sync.atomic.Int32.Add.spec (GF := GF) (hG := hG)) (rw : Loc)
    (Φ : val → IProp GF) :
    isPkgInit pkg_id.sync ∗ rw ↦ sync.rwMutexZero ∗ (rw ↦ sync.rwMutexZero -∗ Φ #()) ⊢
      WP (App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"RLock")) (Val #()) ;;
        App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"RUnlock")) (Val #()))
        {{ Φ }} := by
  iintro ⟨#Hinit, Hrw, H⟩
  wp_apply sync.wp_RWMutex_RLock_owned hAdd rw $$ [$Hrw] as Hrw
  wp_apply sync.wp_RWMutex_RUnlock_owned hAdd rw $$ [$Hrw] as Hrw
  iapply H $$ Hrw

end

/--
info: 'Perennial.OwnedMutexTest.lock_then_share' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms lock_then_share

/--
info: 'Perennial.OwnedMutexTest.rw_lock_unlock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms rw_lock_unlock

end OwnedMutexTest
end Perennial
