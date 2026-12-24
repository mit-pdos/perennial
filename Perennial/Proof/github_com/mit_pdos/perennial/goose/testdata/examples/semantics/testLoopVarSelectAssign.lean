/-
The proof of `testLoopVarSelectAssign` (a goose semantics test, `loopvars.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testLoopVarSelectAssign
public import Perennial.Golang.Theory.Chan

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testLoopVarSelectAssign.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testLoopVarSelectAssign.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply chan.wp_make1 (V := w64) as %ch %γ ⟨#Hch, -, Hoc⟩
  wp_apply_core chan.wp_close (V := w64) ch γ $$ Hch
  iintro -
  unfold closeAu
  iapply ncfupd_of_fupd
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists .Idle
  iframe Hoc
  dsimp only
  iintro Hoc
  imod Hmask with -
  imodintro
  wp_auto
  ihave HI : (∃ (q pv : Loc) (j w : w64),
      "Hcell" ∷ «$iter_i_ptr» ↦ q ∗
      "Hq" ∷ q ↦ j ∗
      "p" ∷ p_ptr ↦ pv ∗
      "v" ∷ v_ptr ↦ w ∗
      "%Hw" ∷ ⌜j = W64 0 ∨ w = W64 0⌝ ∗
      "Hoc" ∷ ownChan γ w64 (.Closed []) ∗
      "Hp" ∷ (⌜j = W64 0 ∧ pv = null⌝ ∨ pv ↦ W64 0 ∗ ⌜j = W64 1 ∨ j = W64 2⌝)
      : IProp GF) $$ [«$iter_i» i p v Hoc]
  · iexists _, _, _, _
    iframe
    isplitr
    · ipureintro; exact .inl rfl
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  wp_if_destruct
  · icases Hp with (%Hp | ⟨Hp, %Hj⟩)
    · obtain ⟨rfl, rfl⟩ := Hp
      wp_auto
      wp_apply_core chan.wp_select_blocking
      iapply BigAndL.bigAndL_singleton.2
      dsimp only [chan.blockingClausePre]
      iexists w64, inferInstance, inferInstance, inferInstance, inferInstance, ch, γ
      isplitr
      · ipureintro; rfl
      iframe Hch
      unfold recvAu
      iapply ncfupd_of_fupd
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hmask
      inext
      iexists .Closed []
      iframe Hoc
      dsimp only
      iintro Hoc
      imod Hmask with -
      imodintro
      wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      isplitr
      · ipureintro; exact .inr rfl
      iright
      iframe
      ipureintro; exact .inl rfl
    · ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
      rw [decide_eq_false Hnn]
      wp_auto
      wp_apply_core chan.wp_select_blocking
      iapply BigAndL.bigAndL_singleton.2
      dsimp only [chan.blockingClausePre]
      iexists w64, inferInstance, inferInstance, inferInstance, inferInstance, ch, γ
      isplitr
      · ipureintro; rfl
      iframe Hch
      unfold recvAu
      iapply ncfupd_of_fupd
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hmask
      inext
      iexists .Closed []
      iframe Hoc
      dsimp only
      iintro Hoc
      imod Hmask with -
      imodintro
      wp_auto
      wp_for_post
      iframe
      iexists _, _, _, _
      iframe
      isplitr
      · ipureintro; exact .inr rfl
      iright
      iframe
      ipureintro
      rcases Hj with rfl | rfl
      · exact .inr rfl
      · exact absurd Hif (by decide)
  · icases Hp with (%Hp | ⟨Hp, %Hj⟩)
    · obtain ⟨rfl, rfl⟩ := Hp
      exact absurd (show uint.Z (W64 0) < uint.Z (W64 2) by decide) Hif
    · rcases Hj with rfl | rfl
      · exact absurd (show uint.Z (W64 1) < uint.Z (W64 2) by decide) Hif
      · obtain rfl : w = W64 0 := Hw.resolve_left (by decide)
        wp_auto
        iexact HΦ

end proof

end Perennial
