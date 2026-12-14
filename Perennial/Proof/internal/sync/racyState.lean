/-
The proof of `internal/sync.racyState`.
-/
module

public import Perennial.Spec.internal.sync.racyState
public import Perennial.Spec.internal.gomodel.Choose
public import Perennial.Spec.internal.gomodel.ChooseUint64
public import Perennial.Spec.sync.atomic.LoadInt32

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

theorem internal.sync.racyState.wp_proof
    (wp_Choose : internal.gomodel.Choose.spec (GF := GF) (hG := hG))
    (wp_ChooseUint64 : internal.gomodel.ChooseUint64.spec (GF := GF) (hG := hG))
    (wp_LoadInt32 : sync.atomic.LoadInt32.spec (GF := GF) (hG := hG)) :
    internal.sync.racyState.spec (GF := GF) (hG := hG) := by
  intro γ m R
  wp_start as #His
  rw [isLock_unseal] at *; unfold isLockDef
  iNamed His
  wp_auto
  wp_apply wp_Choose as %b _
  cases b
  · wp_auto
    wp_apply_core wp_LoadInt32 $$ [] [-]
    · iPkgInit
    iinv Hinv with Hi Hclose
    icases Hi with ⟨%v, %c, %tr, >Hs, Hrest⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists v
    iframe Hs
    iintro Hs
    imod Hmask with _
    imod Hclose $$ [Hs Hrest] with _
    · inext; iexists v, c, tr; iframe
    imodintro
    wp_auto
    iapply HΦ
    itrivial
  · wp_auto
    wp_apply wp_ChooseUint64 as %x _
    iapply HΦ
    itrivial

end proof

end Perennial
