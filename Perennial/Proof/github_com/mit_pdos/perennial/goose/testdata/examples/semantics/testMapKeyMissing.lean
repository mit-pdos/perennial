/-
The proof of `testMapKeyMissing` (a goose semantics test, `map_keys.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapKeyMissing
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.MapKeyBase

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open github_com.mit_pdos.perennial.goose.testdata.examples.semantics
open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapKeyMissing.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapKeyMissing.spec (GF := GF) (hG := hG) := by
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  repeat (first | wp_auto | wp_alloc_anon)
  wp_apply (show MapKeyFnOk (GF := GF) mapKeyLookupNil _ (interface.mkOk go.string #(go!"x")) by map_key_fn)
  repeat (first | wp_auto | wp_alloc_anon)
  wp_apply (show MapKeyFnOk (GF := GF) mapKeyDeleteNil _ (interface.mkOk go.string #(go!"x")) by map_key_fn)
  repeat (first | wp_auto | wp_alloc_anon)
  wp_apply (show MapKeyFnOk (GF := GF) mapKeyLookupEmpty _ (interface.mkOk go.string #(go!"x")) by map_key_fn)
  repeat (first | wp_auto | wp_alloc_anon)
  wp_apply (show MapKeyFnOk (GF := GF) mapKeyDeleteEmpty _ (interface.mkOk go.string #(go!"x")) by map_key_fn)
  repeat (first | wp_auto | wp_alloc_anon)
  iapply HΦ

end proof

end Perennial
