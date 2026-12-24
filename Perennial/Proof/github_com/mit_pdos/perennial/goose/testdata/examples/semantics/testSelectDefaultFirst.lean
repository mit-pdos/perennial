/-
The proof of `testSelectDefaultFirst` (a goose semantics test, `select_default.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultFirst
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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultFirst.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultFirst.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply chan.wp_make2 (V := w64) (W64 1) $$ [] as %c1v %γ1 ⟨#Hc1, %Hcap1, Ho1⟩
  · ipureintro; decide
  wp_apply chan.wp_make1 (V := w64) as %c2v %γ2 ⟨#Hc2, -, Ho2⟩
  wp_apply_core chan.wp_select_nonblocking_alt [iprop(False), iprop(True)] iprop(True)
    $$ [-] []
  · iapply BigSepL2.bigSepL2_cons.2
    isplitr [Ho2]
    · iintro -
      simp only [chan.nonblockingAltClausePre]
      iexists w64, inferInstance, inferInstance, inferInstance, inferInstance, c1v, γ1, W64 42
      isplitr
      · ipureintro; simp
      isplitr
      · iexact Hc1
      unfold nonblockingSendAuAlt
      iapply ncfupd_of_fupd
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hmask
      inext
      iexists .Buffered []
      iframe Ho1
      dsimp only
      rw [ite_eq_left (by rw [Hcap1]; decide), List.nil_append]
      iintro Ho1
      imod Hmask with -
      imodintro
      wp_auto
      wp_apply_core chan.wp_receive (V := w64) c1v γ1 $$ Hc1
      iintro -
      unfold recvAu
      iapply ncfupd_of_fupd
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hmask
      inext
      iexists .Buffered [W64 42]
      iframe Ho1
      dsimp only
      iintro Ho1
      imod Hmask with -
      imodintro
      wp_auto
      iexact HΦ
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
      iexists .Idle
      iframe Ho2
      dsimp only
      iintro -
      imod Hmask with -
      imodintro
      isplit <;> itrivial
  · iintro Hnr
    icases BigSepL.bigSepL_cons.1 $$ Hnr with ⟨Hf, -⟩
    iexfalso; iexact Hf

end proof

end Perennial
