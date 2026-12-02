/-
The proof of `github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Read`: `crypto/rand.Read` returns `len(b), nil`, so the panic is unreachable.
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Read
public import Perennial.Spec.crypto.rand.Read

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

theorem github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Read.wp_proof
    (wp_rand_Read : crypto.rand.Read.spec (GF := GF) (hG := hG)) :
    github_com.mit_pdos.perennial.goose.testdata.examples.cryptorand.Read.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply (wp_slice_make2 (V := w8)) as %sl ⟨Hb, Hcap⟩
  · ipureintro; word
  ihave %Hlen := ownSlice_len _ _ _ $$ Hb
  wp_apply wp_rand_Read $$ [$Hb] as ⟨%ys, %Hys, Hb⟩
  iapply HΦ
  iexists ys
  iframe Hb
  ipureintro; simpa using Hys

end proof

end Perennial
