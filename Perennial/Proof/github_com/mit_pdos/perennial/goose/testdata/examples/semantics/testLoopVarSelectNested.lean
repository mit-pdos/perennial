/-
The proof of `testLoopVarSelectNested` (a goose semantics test, `loopvars.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testLoopVarSelectNested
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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testLoopVarSelectNested.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testLoopVarSelectNested.spec (GF := GF) (hG := hG) := by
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
  ihave HI : (∃ (q pv : Loc) (j : w64),
      "Hcell" ∷ «$iter_i_ptr» ↦ q ∗
      "Hq" ∷ q ↦ j ∗
      "p" ∷ p_ptr ↦ pv ∗
      "Hoc" ∷ ownChan γ w64 (.Closed []) ∗
      "Hp" ∷ (⌜j = W64 0 ∧ pv = null⌝ ∨ pv ↦ W64 0 ∗ ⌜j = W64 1 ∨ j = W64 2⌝)
      : IProp GF) $$ [«$iter_i» i p Hoc]
  · iexists _, _, _
    iframe
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  wp_if_destruct
  · have Hi := Hif
    clear Hif
    icases Hp with (%Hp | ⟨Hp, %Hj⟩)
    · obtain ⟨rfl, rfl⟩ := Hp
      ihave HJ : (∃ (k : w64) (pv : Loc),
          "j" ∷ j_ptr ↦ k ∗
          "p" ∷ p_ptr ↦ pv ∗
          "Hoc" ∷ ownChan γ w64 (.Closed []) ∗
          "%Hk" ∷ ⌜k = W64 0 ∧ pv = null ∨ k = W64 1 ∧ pv = q⌝ : IProp GF) $$ [j p Hoc]
      · iexists _, _
        iframe
        ipureintro; exact .inl ⟨rfl, rfl⟩
      wp_for HJ
      wp_if_destruct
      · obtain ⟨rfl, rfl⟩ : k = W64 0 ∧ pv = null :=
          Hk.resolve_right fun h => absurd Hif (by rw [h.1]; decide)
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
        iexists _, _
        iframe
        ipureintro; exact .inr ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ : k = W64 1 ∧ pv = q :=
          Hk.resolve_left fun h => Hif (by rw [h.1]; decide)
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        iright
        iframe
        ipureintro
        exact .inl rfl
    · ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hp
      ihave HJ : (∃ (k : w64),
          "j" ∷ j_ptr ↦ k ∗
          "p" ∷ p_ptr ↦ pv ∗
          "Hoc" ∷ ownChan γ w64 (.Closed []) ∗
          "%Hk" ∷ ⌜k = W64 0 ∨ k = W64 1⌝ : IProp GF) $$ [j p Hoc]
      · iexists _
        iframe
        ipureintro; exact .inl rfl
      wp_for HJ
      wp_if_destruct
      · obtain rfl : k = W64 0 := Hk.resolve_right fun h => absurd Hif (by rw [h]; decide)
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
        iexists _
        iframe
        ipureintro; exact .inr rfl
      · clear Hk
        wp_for_post
        iframe
        iexists _, _, _
        iframe
        iright
        iframe
        ipureintro
        rcases Hj with rfl | rfl
        · exact .inr rfl
        · exact absurd Hi (by decide)
  · icases Hp with (%Hp | ⟨Hp, %Hj⟩)
    · obtain ⟨rfl, rfl⟩ := Hp
      exact absurd (show uint.Z (W64 0) < uint.Z (W64 2) by decide) Hif
    · rcases Hj with rfl | rfl
      · exact absurd (show uint.Z (W64 1) < uint.Z (W64 2) by decide) Hif
      · wp_auto
        iexact HΦ

end proof

end Perennial
