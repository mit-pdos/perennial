/-
The proof of `strings.Split`.
-/
module

public import Perennial.Spec.strings.Split
public import Perennial.Spec.strings.genSplit

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

theorem strings.Split.wp_proof
    (wp_genSplit : strings.genSplit.spec (GF := GF) (hG := hG)) :
    strings.Split.spec (GF := GF) (hG := hG) := by
  intro s sep Hsep
  wp_start as #Hinit
  wp_auto
  wp_apply wp_genSplit s sep (W64 0) (W64 (-1)) (by decide)
    (by rw [show sint.Z (W64 0) = 0 from rfl]; omega) as %sl ⟨Hsl, Hcap, -⟩
  have Heq : strings.splitPieces s sep 0 (sint.Z (W64 (-1))) = strings.split s sep :=
    strings.splitN_neg s sep Hsep _ (by decide)
  rw [Heq]
  iapply HΦ
  iframe

end proof

end Perennial
