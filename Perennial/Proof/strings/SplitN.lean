/-
The proof of `strings.SplitN`.
-/
module

public import Perennial.Spec.strings.SplitN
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

theorem strings.SplitN.wp_proof
    (wp_genSplit : strings.genSplit.spec (GF := GF) (hG := hG)) :
    strings.SplitN.spec (GF := GF) (hG := hG) := by
  intro s sep n Hlen
  wp_start as #Hinit
  wp_auto
  wp_apply wp_genSplit s sep (W64 0) n (by decide)
    (by rw [show sint.Z (W64 0) = 0 from rfl]; omega) Hlen as %sl ⟨Hsl, Hcap, %Hnil⟩
  iapply HΦ
  unfold strings.splitN
  iframe
  ipureintro; exact Hnil

end proof

end Perennial
