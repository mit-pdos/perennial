/-
**A `sync.RWMutex` no other thread can reach**: sequential specs of its `RLock`, `RUnlock`, `Lock`
and `Unlock` on memory the caller owns (`sync.wp_RWMutex_RLock_owned`, ...). With no other thread
each call takes its fast path, and the memory goes through the values `rwMutexZero` (unlocked, as
allocated), `rwMutexR1` (one reader) and `rwMutexW` (write-locked, its `w` held:
`sync.lockedMutex`), back to `rwMutexZero`, which `init_RWMutex` can still turn into a lock once
the memory is shared. Over `sync/atomic`'s `Int32.Add` spec (a hypothesis) and the owned `Mutex`
specs (`MutexOwned`).
-/
module

public import Perennial.Spec.sync.atomic.Int32__Add
public import Perennial.Proof.sync.MutexOwned

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section defs
variable [GooseExts]

/-- An unlocked `RWMutex`, as allocated. -/
abbrev sync.rwMutexZero : sync.RWMutex := zero_val sync.RWMutex

/-- An `RWMutex` with one reader and no writer. -/
def sync.rwMutexR1 : sync.RWMutex :=
  sync.RWMutex.mk (zero_val _) (W32 0) (W32 0) { «_#0'» := zero_val _, v' := W32 1 }
    { «_#0'» := zero_val _, v' := W32 0 }

/-- A write-locked `RWMutex` with no reader. -/
def sync.rwMutexW : sync.RWMutex :=
  sync.RWMutex.mk sync.lockedMutex (W32 0) (W32 0) { «_#0'» := zero_val _, v' := W32 (-(1073741824 : Int)) }
    { «_#0'» := zero_val _, v' := W32 0 }

end defs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

theorem sync.wp_RWMutex_RLock_owned (hAdd : sync.atomic.Int32.Add.spec (GF := GF) (hG := hG)) (rw : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ rw ↦ sync.rwMutexZero }}
      (App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"RLock")) (Val #()))
    {{ RET #(); rw ↦ sync.rwMutexR1 }} := by
  wp_start as Hrw
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrw
  iStructNamed Hrw
  wp_auto
  wp_apply_core hAdd $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists (W32 0)
  simp only [sync.atomic.ownInt32_unseal, sync.atomic.ownInt32Def]
  rw [show sync.rwMutexZero.readerCount' = ({ «_#0'» := zero_val _, v' := W32 0 } : sync.atomic.Int32) from rfl]
  iframe readerCount
  iintro readerCount
  imod Hmask with _
  imodintro
  wp_auto
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, sync.rwMutexR1]
  iframe

theorem sync.wp_RWMutex_RUnlock_owned (hAdd : sync.atomic.Int32.Add.spec (GF := GF) (hG := hG)) (rw : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ rw ↦ sync.rwMutexR1 }}
      (App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"RUnlock")) (Val #()))
    {{ RET #(); rw ↦ sync.rwMutexZero }} := by
  wp_start as Hrw
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrw
  iStructNamed Hrw
  wp_auto
  wp_apply_core hAdd $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists (W32 1)
  simp only [sync.atomic.ownInt32_unseal, sync.atomic.ownInt32Def]
  rw [show sync.rwMutexR1.readerCount' = ({ «_#0'» := zero_val _, v' := W32 1 } : sync.atomic.Int32) from rfl]
  iframe readerCount
  iintro readerCount
  imod Hmask with _
  imodintro
  wp_auto
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, sync.rwMutexR1]
  iframe

theorem sync.wp_RWMutex_Lock_owned (hAdd : sync.atomic.Int32.Add.spec (GF := GF) (hG := hG)) (rw : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ rw ↦ sync.rwMutexZero }}
      (App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"Lock")) (Val #()))
    {{ RET #(); rw ↦ sync.rwMutexW }} := by
  wp_start as Hrw
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrw
  iStructNamed Hrw
  wp_auto
  rw [show sync.rwMutexZero.w' = zero_val sync.Mutex from rfl]
  wp_apply sync.wp_Mutex_Lock_owned $$ [$w] as w
  (try wp_auto)
  wp_apply_core hAdd $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists (W32 0)
  simp only [sync.atomic.ownInt32_unseal, sync.atomic.ownInt32Def]
  rw [show sync.rwMutexZero.readerCount' = ({ «_#0'» := zero_val _, v' := W32 0 } : sync.atomic.Int32) from rfl]
  iframe readerCount
  iintro readerCount
  imod Hmask with _
  imodintro
  wp_auto
  iapply HΦ
  rw [show (W32 0 + W32 (-1073741824) : w32) = W32 (-1073741824) by decide]
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, sync.rwMutexW]
  iframe

theorem sync.wp_RWMutex_Unlock_owned (hAdd : sync.atomic.Int32.Add.spec (GF := GF) (hG := hG)) (rw : Loc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ rw ↦ sync.rwMutexW }}
      (App (Val (rw @!! go.GoType.PointerType sync.RWMutex.ty @!! go!"Unlock")) (Val #()))
    {{ RET #(); rw ↦ sync.rwMutexZero }} := by
  wp_start as Hrw
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hrw
  iStructNamed Hrw
  wp_auto
  wp_apply_core hAdd $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists (W32 (-1073741824))
  simp only [sync.atomic.ownInt32_unseal, sync.atomic.ownInt32Def]
  rw [show sync.rwMutexW.readerCount' =
    ({ «_#0'» := zero_val _, v' := W32 (-1073741824) } : sync.atomic.Int32) from rfl]
  iframe readerCount
  iintro readerCount
  imod Hmask with _
  imodintro
  wp_auto
  rw [show (W32 (-1073741824) + W32 1073741824 : w32) = W32 0 by decide]
  irevert HΦ w writerSem readerSem readerWait readerCount r i rw
  iclear ∗
  iintro HΦ w writerSem readerSem readerWait readerCount r i rw
  wp_for
  rw [show sync.rwMutexW.w' = sync.lockedMutex from rfl]
  wp_apply sync.wp_Mutex_Unlock_owned $$ [$w] as w
  (try wp_auto)
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef, sync.rwMutexW]
  iframe

end proof

end Perennial
