/-
The proof of `testOpAssignMapKeyOnce` (a goose semantics test, `evalorder.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testOpAssignMapKeyOnce

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testOpAssignMapKeyOnce.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testOpAssignMapKeyOnce.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply (wp_map_make1 (K := w64) (V := w64)) with %m Hm
  wp_apply wp_mapInsert $$ Hm with Hm
  wp_apply wp_mapInsert $$ Hm with Hm
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_map_lookup1) $$ Hm with Hm
  wp_apply wp_mapInsert $$ Hm with Hm
  wp_apply (wp_map_lookup1) $$ Hm with Hm
  wp_apply (wp_map_lookup1) $$ Hm with Hm
  iexact HΦ

end proof

end Perennial
