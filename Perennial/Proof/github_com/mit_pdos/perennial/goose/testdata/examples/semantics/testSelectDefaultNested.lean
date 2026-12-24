/-
The proof of `testSelectDefaultNested` (a goose semantics test, `select_default.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultNested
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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultNested.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultNested.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply chan.wp_make1 (V := w64) as %c2v %γ2 ⟨#Hc2, -, Ho2⟩
  wp_apply_core chan.wp_close (V := w64) c2v γ2 $$ Hc2
  iintro -
  unfold closeAu
  iapply ncfupd_of_fupd
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists .Idle
  iframe Ho2
  dsimp only
  iintro Ho2
  imod Hmask with -
  imodintro
  wp_auto
  wp_apply_core chan.wp_select_nonblocking_nil
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · iright
      iapply chan.nilClausePre_recv w64 (zero_val GoChan) _ rfl
    iapply BigAndL.bigAndL_singleton.2
    iright
    iapply chan.nilClausePre_recv w64 (zero_val GoChan) _ rfl
  wp_auto
  wp_apply_core chan.wp_select_nonblocking_alt [iprop(False)] iprop(True) $$ [-] []
  · iapply BigSepL2.bigSepL2_singleton.2
    iintro -
    simp only [chan.nonblockingAltClausePre]
    iexists w64, inferInstance, inferInstance, inferInstance, inferInstance, c2v, γ2
    isplitr
    · ipureintro; simp
    isplitr
    · iexact Hc2
    unfold nonblockingRecvAuAlt
    iapply ncfupd_of_fupd
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists .Closed []
    iframe Ho2
    dsimp only
    iintro -
    imod Hmask with -
    imodintro
    wp_auto
    iexact HΦ
  · iintro Hnr
    icases BigSepL.bigSepL_singleton.1 $$ Hnr with Hf
    iexfalso; iexact Hf

end proof

end Perennial
