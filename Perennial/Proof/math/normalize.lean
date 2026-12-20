/-
The proof of `math.normalize`.
-/
module

public import Perennial.Spec.math.normalize
public import Perennial.Spec.math.Abs
public import Perennial.Golang.Theory.Float

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

theorem math.normalize.wp_proof
    (wp_Abs : math.Abs.spec (GF := GF) (hG := hG)) :
    math.normalize.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  wp_auto
  wp_apply wp_Abs
  generalize h : (float64Leb (x &&& ~~~W64 9223372036854775808) (W64 4503599627370496) &&
      !float64Eq (x &&& ~~~W64 9223372036854775808) (W64 4503599627370496)) = b
  change math.needsNormalization x = b at h
  cases b
  · wp_auto; iapply HΦ; ipureintro; exact fun _ => ⟨rfl, rfl⟩
  wp_auto
  wp_apply wp_float64_mul as %_ -
  iapply HΦ; ipureintro; simp [h]

end proof

end Perennial
