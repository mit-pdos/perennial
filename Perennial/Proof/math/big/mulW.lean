/-
The proof of `math/big.mulW`.
-/
module

public import Perennial.Spec.math.big.mulW
public import Perennial.Spec.math.big.nat__mulAddWW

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

theorem math.big.mulW.wp_proof
    (wp_mulAddWW : math.big.nat.mulAddWW.spec (GF := GF) (hG := hG)) :
    math.big.mulW.spec (GF := GF) (hG := hG) := fun p q z x neg w => by
  wp_start as ⟨Hq, Hp⟩
  unfold signedInt
  icases Hq with ⟨%b, %xs, Hq, Hxs, Hxc, %hx⟩
  by_cases he : p = q
  · subst q
    simp only [↓reduceIte]
    wp_auto
    wp_method_call
    wp_auto
    have h := wp_mulAddWW b.abs' b.abs' xs xs none w (W64 0) (by simp [sameInput])
    simp only [operand] at h
    wp_apply h $$ [$Hxs $Hxc] as %r ⟨%rs, Hr, Hrc, -, -, %hr⟩
    iapply HΦ
    iframe Hp
    iexists _, rs
    iframe
    ipureintro
    exact ⟨signed_scale _ _ _ _ _ _ hx.1 hr.2, hr.1⟩
  simp only [ite_eq_right he]
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, -⟩
  wp_auto
  wp_method_call
  wp_auto
  have h := wp_mulAddWW a.abs' b.abs' ws xs (some (DFrac.own 1)) w (W64 0) (by simp [sameInput])
  simp only [operand] at h
  wp_apply h $$ [$Hws $Hwc $Hxs] as %r ⟨%rs, Hr, Hrc, -, Hxs, %hr⟩
  iapply HΦ
  isplitl [Hp Hr Hrc]
  · iexists _, rs
    iframe
    ipureintro
    exact ⟨signed_scale _ _ _ _ _ _ hx.1 hr.2, hr.1⟩
  iexists b, xs
  iframe
  ipureintro; exact hx

end proof

end Perennial
