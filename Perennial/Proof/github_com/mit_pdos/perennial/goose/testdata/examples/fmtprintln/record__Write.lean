/-
The proof of `github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.Write`.
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record__Write

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.Write.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.Write.spec (GF := GF) (hG := hG) := by
  intro r x sl bs
  wp_start as ⟨Hr, Hsl⟩
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hsl
  wp_apply wp_bytes_to_string $$ Hsl as Hsl
  try wp_auto
  rw [show sl.len = W64 (bs.length : Int) by word]
  iapply HΦ
  iframe

end proof

end Perennial
