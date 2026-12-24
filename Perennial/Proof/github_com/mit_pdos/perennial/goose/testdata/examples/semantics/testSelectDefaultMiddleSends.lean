/-
The proof of `testSelectDefaultMiddleSends` (a goose semantics test, `select_default.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultMiddleSends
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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultMiddleSends.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testSelectDefaultMiddleSends.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  steps
  wp_apply_core chan.wp_select_nonblocking_nil
  isplit
  · iapply BigAndL.bigAndL_cons.2
    isplit
    · iright
      iapply chan.nilClausePre_send (zero_val GoChan) _ _ rfl
    iapply BigAndL.bigAndL_singleton.2
    iright
    iapply chan.nilClausePre_send (zero_val GoChan) _ _ rfl
  wp_auto
  iexact HΦ

end proof

end Perennial
