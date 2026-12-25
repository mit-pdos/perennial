/-
The proof of `log.Logger.SetOutput`.
-/
module

public import Perennial.Spec.log.Logger__SetOutput
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.atomic.Bool__Store

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

theorem log.Logger.SetOutput.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Store : sync.atomic.Bool.Store.spec (GF := GF) (hG := hG)) :
    log.Logger.SetOutput.spec (GF := GF) (hG := hG) := by
  intro l w
  wp_start as Hl
  -- `io.Discard` holds `discard{}`
  ihave #Hio : isPkgInit (PROP := IProp GF) pkg_id.io $$ []
  · iPkgInit
  ihave Hi := io.isInit_access $$ Hio
  icases Hi with ⟨-, -, -, -, -, -, -, -, -, -, #HD, -⟩
  unfold log.ownLogger log.ownLoggerDiscard
  icases Hl with ⟨%b, #Hmu, Hp, Hf, Hd⟩
  wp_apply wp_with_defer as %defer Hdefer
  icases Hmu with ⟨%γm, #Hmu⟩
  wp_apply wp_Lock $$ [$Hmu] as ⟨Hlocked, ⟨%w0, Hout⟩⟩
  -- `w == io.Discard` (no panic: `discard` is comparable)
  rcases w with ii | _
  case' ok =>
    wp_auto
    by_cases h : ii.ty = io.discard.ty <;> simp only [h, ↓reduceIte]
  all_goals wp_auto
  all_goals
    wp_apply_core (wp_Store _ _) $$ [] [-]
    · iPkgInit
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists b
    iframe Hd
    iintro Hd
    imod Hmask with _
    imodintro
    wp_auto
    -- the deferred `outMu.Unlock()`
    wp_apply wp_Unlock $$ [$Hmu $Hlocked Hout]
    · iexists _; iexact Hout
    iapply HΦ
    iframe Hmu Hp Hf
    first
    | (rw [show log.isDiscardWriter (interface.ok ii) = true from decide_eq_true h]; iexact Hd)
    | (rw [show log.isDiscardWriter (interface.ok ii) = false from decide_eq_false h]; iexact Hd)
    | (rw [show log.isDiscardWriter interface.nil = false from rfl]; iexact Hd)

end proof

end Perennial
