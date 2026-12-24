/-
The proof of `testRangeVarSelectClosure` (a goose semantics test, `loopvars.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testRangeVarSelectClosure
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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testRangeVarSelectClosure.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testRangeVarSelectClosure.spec (GF := GF) (hG := hG) := by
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
  wp_apply wp_slice_literal (V := w64) [W64 1, W64 2]
  isplitr
  · ipureintro; rfl
  iintro %vs_l ⟨Hvs, -⟩
  generalize hvs : slice.mk vs_l _ _ = vs
  ihave %Hlen := ownSlice_len _ _ _ $$ Hvs
  wp_auto
  ihave HI : (∃ (i : w64) (fv : GoFunc),
      "i" ∷ i_ptr ↦ i ∗
      "f" ∷ f_ptr ↦ fv ∗
      "Hvs" ∷ vs ↦* [W64 1, W64 2] ∗
      "Hoc" ∷ ownChan γ w64 (.Closed []) ∗
      "Hf" ∷ (⌜i = W64 0 ∧ fv = zero_val GoFunc⌝ ∨
        ∃ q : Loc, q ↦ W64 1 ∗
          ⌜(i = W64 1 ∨ i = W64 2) ∧
            fv = func.mk BAnon BAnon gl(let: "$res0" := (GoAlloc go.uint64) ((GoZeroVal go.uint64) #()) in
              exceptionDo (let: "$r0" := ![go.uint64] #q in do: "$res0" <-[go.uint64] "$r0" ;;; return: #()) ;;
              ![go.uint64] "$res0")⌝)
      : IProp GF) $$ [i f Hvs Hoc]
  · iexists _, _
    iframe
    ileft; ipureintro; exact ⟨rfl, rfl⟩
  wp_for HI
  have hlen2 : vs.len = W64 2 := by simp at Hlen; word
  rw [hlen2]
  wp_if_destruct
  · icases Hf with (%Hf | ⟨%q, Hq, %Hf⟩)
    · obtain ⟨rfl, rfl⟩ := Hf
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hlen2]; decide⟩)]
      wp_apply wp_load_slice_index _ _ _ _ (W64 1) (by decide) $$ [Hvs] with Hvs
      · iframe; ipureintro; rfl
      wp_func_lits
      wp_auto
      rw [decide_eq_true (show zero_val GoFunc = func.nil from rfl)]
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
      iright
      iexists _
      iframe
      ipureintro; exact ⟨.inl rfl, rfl⟩
    · obtain ⟨Hi, rfl⟩ := Hf
      obtain rfl : i = W64 1 := Hi.resolve_right fun h => absurd Hif (by rw [h]; decide)
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by decide, by rw [hlen2]; decide⟩)]
      wp_apply wp_load_slice_index _ _ _ _ (W64 2) (by decide) $$ [Hvs] with Hvs
      · iframe; ipureintro; rfl
      wp_func_lits
      wp_auto
      rw [decide_eq_false (by intro h; cases h)]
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
      iright
      iexists _
      iframe
      ipureintro; exact ⟨.inr rfl, rfl⟩
  · icases Hf with (%Hf | ⟨%q, Hq, %Hf⟩)
    · exact absurd (by rw [Hf.1]; decide) Hif
    · obtain ⟨-, rfl⟩ := Hf
      steps
      iexact HΦ

end proof

end Perennial
