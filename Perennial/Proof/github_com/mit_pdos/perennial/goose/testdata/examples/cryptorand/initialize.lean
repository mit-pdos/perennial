/-
The proof of `github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.initialize'`.
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.initialize
public import Perennial.Spec.crypto.rand.initialize
public import Perennial.Spec.io.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.initialize'.wp_proof
    (wp_rand_initialize : crypto.rand.initialize'.spec (GF := GF) (hG := hG))
    (wp_io_initialize : io.initialize'.spec (GF := GF) (hG := hG)) :
    github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.initialize'.spec (GF := GF) (hG := hG) := by
  intro Hoff get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_io_initialize _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hio⟩
  wp_apply wp_rand_initialize Hoff _ Hinit.2.1 $$ Hown as ⟨Hown, #Hrand⟩
  iframe Hown
  is_pkg_init_finish

end proof

end Perennial
