/-
The proof of `internal/sync.(*Mutex).Unlock`.
-/
module

public import Perennial.Spec.internal.sync.Mutex__Unlock
public import Perennial.Spec.internal.sync.Mutex__unlockSlow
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

/-- `Unlock`'s `AddInt32` of `-mutexLocked`. -/
theorem unlock_step (γ : LockNames) (R : IProp GF) (v c : w32) (tr : Bool) :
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

theorem internal.sync.Mutex.Unlock.wp_proof
    (wp_AddInt32 : sync.atomic.AddInt32.spec (GF := GF) (hG := hG))
    (wp_unlockSlow : internal.sync.Mutex.unlockSlow.spec (GF := GF) (hG := hG)) :
    internal.sync.Mutex.Unlock.spec (GF := GF) (hG := hG) := by
  intro γ m R
  wp_start as ⟨#His, Hown, HR⟩
  simp only [internal.sync.mutexLocked]
  rw [ownLock_unseal]; unfold ownLockDef
  wp_auto
  wp_apply_core wp_add_state wp_AddInt32 γ m R (W32 (-1)) iprop(tok γ.lk ∗ R)
    (fun w => iprop(⌜bL w = false⌝ ∗ (if bS w then ownHandoff γ R else iprop(True))))
    (unlock_step γ R) $$ [] His [Hown HR]
  · iPkgInit
  · iframe
  iintro %w ⟨%hL, Hh⟩
  wp_auto
  wp_if_destruct
  · iapply HΦ
    itrivial
  · wp_apply wp_unlockSlow γ m R w $$ [$His $Hh]
    · ipureintro; exact hL
    iapply HΦ
    itrivial

end proof

end Perennial
