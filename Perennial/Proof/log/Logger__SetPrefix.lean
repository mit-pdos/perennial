/-
The proof of `log.Logger.SetPrefix`.
-/
module

public import Perennial.Spec.log.Logger__SetPrefix
public import Perennial.Spec.sync.atomic.Pointer__Store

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

theorem log.Logger.SetPrefix.wp_proof
    (wp_Store : sync.atomic.Pointer.Store.spec (GF := GF) (hG := hG)) :
    log.Logger.SetPrefix.spec (GF := GF) (hG := hG) := by
  intro l d pfx
  wp_start as Hl
  unfold log.ownLoggerDiscard
  icases Hl with ⟨#Hmu, ⟨%p, Hp⟩, Hf, Hd⟩
  wp_auto
  wp_apply_core (wp_Store (T' := GoString) go.string _ _) $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists p
  iframe Hp
  iintro Hp
  imod Hmask with _
  imodintro
  wp_auto
  iapply HΦ
  iframe Hmu Hf Hd
  iexists _
  iexact Hp

end proof

end Perennial
