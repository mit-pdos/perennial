/-
The proof of `runtime.NumCPU`.
-/
module

public import Perennial.Spec.runtime.NumCPU
public import Perennial.Spec.runtime.processors

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : runtime.Assumptions]

theorem runtime.NumCPU.wp_proof
    (wp_processors : runtime.processors.spec (GF := GF) (hG := hG)) :
    runtime.NumCPU.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply wp_processors as %k -
  iapply HΦ
  itrivial

end proof

end Perennial
