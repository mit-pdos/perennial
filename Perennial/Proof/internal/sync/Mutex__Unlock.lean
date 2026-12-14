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
    (step_unlock_add γ R) $$ [] His [Hown HR]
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
