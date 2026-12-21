/-
The proof of `math/big.Int.Abs`.
-/
module

public import Perennial.Spec.math.big.Int__Abs
public import Perennial.Spec.math.big.Int__Set

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.Int.Abs.wp_frac (dq : DFrac)
    (wp_Set : math.big.Int.Set.fracSpec (GF := GF) (hG := hG) dq) :
    math.big.Int.Abs.fracSpec (GF := GF) (hG := hG) dq := fun p q z x => by
  wp_start as H
  wp_auto
  wp_apply wp_Set p q z x $$ H as ⟨Hp, Hq⟩
  unfold ownInt
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, %hx, %hn, %hz⟩
  wp_auto
  iapply HΦ
  iframe Hq
  iexists _, ws
  iframe
  ipureintro
  refine ⟨?_, hn, fun _ => rfl⟩
  have := natValue_nonneg ws
  simp only [Bool.false_eq_true, ↓reduceIte]
  split at hx <;> omega

theorem math.big.Int.Abs.wp_proof
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG)) :
    math.big.Int.Abs.spec (GF := GF) (hG := hG) := by
  simpa [math.big.Int.Abs.fracSpec, math.big.Int.Abs.spec] using
    (math.big.Int.Abs.wp_frac (GF := GF) (.own 1)
      (by simpa [math.big.Int.Set.fracSpec, math.big.Int.Set.spec] using wp_Set))

end proof

end Perennial
