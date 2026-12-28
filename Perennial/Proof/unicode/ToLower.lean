/-
The proof of `unicode.ToLower`.
-/
module

public import Perennial.Spec.unicode.ToLower
public import Perennial.Spec.unicode.To_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

theorem unicode.ToLower.wp_proof (wp_To : unicode.To.spec (GF := GF) (hG := hG)) :
    unicode.ToLower.spec (GF := GF) (hG := hG) := by
  intro r
  generalize hv : unicode.toLower r = v
  unfold unicode.toLower at hv
  wp_start
  wp_auto
  wp_if_destruct
  · rw [ite_eq_left (by word)] at hv
    repeat' (first | wp_if_destruct | wp_auto)
    all_goals (
      split at hv <;> first
        | (exfalso; word)
        | (subst hv; iapply HΦ; itrivial))
  · rw [ite_eq_right (by word)] at hv
    wp_apply wp_To (W64 1) r
    · ipureintro; decide
    subst hv
    iapply HΦ; itrivial

end proof

end Perennial
