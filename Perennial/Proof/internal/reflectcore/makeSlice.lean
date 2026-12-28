/-
The proof of `internal.reflectcore.makeSlice`.
-/
module

public import Perennial.Spec.internal.reflectcore.makeSlice

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.makeSlice.wp_proof :
    internal.reflectcore.makeSlice.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ n c hn hc
  wp_start
  wp_auto
  wp_apply wp_slice_make3_nn (V := V) n c ⟨hn, hc⟩ as %sl ⟨Hsl, Hcap, %hcap⟩
  try wp_auto
  iapply HΦ
  iframe
  ipureintro
  exact hcap

end proof

end Perennial
