/-
The proof of `strings.ReplaceAll`.
-/
module

public import Perennial.Spec.strings.ReplaceAll
public import Perennial.Spec.strings.Replace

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

theorem strings.ReplaceAll.wp_proof
    (wp_Replace : strings.Replace.spec (GF := GF) (hG := hG)) :
    strings.ReplaceAll.spec (GF := GF) (hG := hG) := by
  intro s old new hold hs hlen
  wp_start
  wp_auto
  wp_apply wp_Replace s old new (W64 (-1)) hold hs (by rw [ite_eq_left (by decide)]; exact hlen)
  iapply HΦ
  itrivial

end proof

end Perennial
