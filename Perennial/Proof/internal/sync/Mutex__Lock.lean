/-
The proof of `internal/sync.(*Mutex).Lock`.
-/
module

public import Perennial.Spec.internal.sync.Mutex__Lock
public import Perennial.Spec.internal.sync.Mutex__lockSlow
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

theorem internal.sync.Mutex.Lock.wp_proof
    (wp_CompareAndSwapInt32 : sync.atomic.CompareAndSwapInt32.spec (GF := GF) (hG := hG))
    (wp_lockSlow : internal.sync.Mutex.lockSlow.spec (GF := GF) (hG := hG)) :
    internal.sync.Mutex.Lock.spec (GF := GF) (hG := hG) := by
  intro γ m R
  wp_start as #His
  simp only [internal.sync.mutexLocked]
  wp_auto
  have Hstep : ∀ c tr, ⊢ lockGhost γ R (W32 0) c tr -∗ iprop(True) ==∗
      lockGhost γ R (W32 1) c tr ∗ iprop(ownLock γ m ∗ R) := by
    intro c tr
    iintro Hg _
    imod step_acquire γ R (W32 0) (W32 1) c tr false (by decide) (by decide) (by decide)
      (by decide) (by decide) $$ Hg [] with ⟨Hg, Hlk, HR⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    imodintro
    rw [ownLock_unseal]; unfold ownLockDef
    iframe
  wp_apply_core wp_cas_state wp_CompareAndSwapInt32 γ m R (W32 0) (W32 1) iprop(True)
    iprop(ownLock γ m ∗ R) Hstep $$ [] His []
  · iPkgInit
  iintro %b Hb
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_apply wp_lockSlow γ m R $$ [$His] as Hl
    iapply HΦ $$ Hl
  · simp only [↓reduceIte]
    wp_auto
    iapply HΦ $$ Hb

end proof

end Perennial
