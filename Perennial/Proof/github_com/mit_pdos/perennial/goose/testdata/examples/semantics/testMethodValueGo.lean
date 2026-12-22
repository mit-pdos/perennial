/-
The proof of `testMethodValueGo` (a goose semantics test, `method_values.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMethodValueGo
public import Perennial.Golang.Theory.Chan.Idioms.Bag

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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMethodValueGo.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMethodValueGo.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply chan.wp_make1 (V := w64) as %ch %γ ⟨#Hch, -, Hoc⟩
  imod start_bag (fun v : w64 => iprop(⌜v = W64 1⌝)) _ ch γ trivial $$ Hch Hoc with #Hbag
  ipersist ch
  wp_apply wp_fork
  · wp_method_call
    wp_call
    wp_auto
    wp_apply wp_bag_send (t := go.uint64) γ ch (W64 1) _ $$ [$Hbag]
    · ipureintro; rfl
    itrivial
  wp_apply wp_bag_receive (t := go.uint64) γ ch _ $$ [$Hbag] as %v %Hv
  subst Hv
  simp only [_root_.decide_true]
  iexact HΦ

end proof

end Perennial
