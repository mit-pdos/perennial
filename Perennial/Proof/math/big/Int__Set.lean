/-
The proof of `math/big.Int.Set`.
-/
module

public import Perennial.Spec.math.big.Int__Set
public import Perennial.Spec.math.big.nat__set
public import Perennial.Proof.math.big.Fractional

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

theorem math.big.Int.Set.wp_frac (dq : DFrac)
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG)) :
    math.big.Int.Set.fracSpec (GF := GF) (hG := hG) dq := fun p q z x => by
  wp_start as H
  wp_auto
  by_cases he : p = q
  · subst q
    simp only [↓reduceIte, decide_true, Bool.not_true]
    wp_auto
    iapply HΦ $$ H
  simp only [he, ↓reduceIte, decide_false, Bool.not_false]
  unfold ownInt
  icases H with ⟨⟨%a, %xs, Hq, Hxs, Hxc, %hx⟩, %b, %ws, Hp, Hws, Hwc, -⟩
  icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hback⟩
  wp_auto
  wp_method_call
  wp_auto
  have hset := wp_set b.abs' ws a.abs' xs (some dq) (by intro h; contradiction) b.abs' rfl rfl
  simp only [operand] at hset
  wp_apply hset $$ [$Hws $Hwc $Hxs] as %r ⟨Hr, Hrc, -, Hxs⟩
  ihave Hq := Hback $$ Hqn Hqa
  iapply HΦ
  isplitl [Hp Hr Hrc]
  · iexists _, xs
    iframe
    ipureintro
    exact hx
  iexists a, xs
  iframe
  ipureintro
  exact hx

theorem math.big.Int.Set.wp_proof
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG)) :
    math.big.Int.Set.spec (GF := GF) (hG := hG) := by
  simpa [math.big.Int.Set.fracSpec, math.big.Int.Set.spec] using
    (math.big.Int.Set.wp_frac (GF := GF) (.own 1) wp_set)

end proof

end Perennial
