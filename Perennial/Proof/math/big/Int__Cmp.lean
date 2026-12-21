/-
The proof of `math/big.Int.Cmp`.
-/
module

public import Perennial.Spec.math.big.Int__Cmp
public import Perennial.Spec.math.big.nat__cmp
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

theorem math.big.Int.Cmp.wp_frac (dq dr : DFrac)
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG)) :
    math.big.Int.Cmp.fracSpec (GF := GF) (hG := hG) dq dr := fun p q x y => by
  wp_start as ⟨Hp, Hq⟩
  unfold ownInt
  icases Hp with ⟨%a, %xs, Hp, Hxs, Hxc, %hx, %hnx, %hzx⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  by_cases he : p = q
  · subst q
    simp only [↓reduceIte]
    icases Hq with %hxy
    subst y
    wp_auto
    rw [Int.sub_self, Int.sign_zero, show zero_val w64 = W64 0 from rfl]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    isplitl [Hp Hxs Hxc]
    · iexists a, xs
      iframe
      ipureintro
      exact ⟨hx, hnx, hzx⟩
    ipureintro
    rfl
  simp only [ite_eq_right he]
  icases Hq with ⟨%b, %ys, Hq, Hys, Hyc, %hy, %hny, %hzy⟩
  icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
  wp_auto
  rw [decide_eq_false he]
  wp_auto
  cases ha : a.neg' <;> cases hb : b.neg'
  all_goals
    simp only [ha, Bool.false_eq_true, ↓reduceIte] at hx
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
  case' false.false =>
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_cmp _ _ xs ys _ _ (fun _ => hnx) (fun _ => hny) $$ [$Hxs $Hys] as ⟨Hxs, Hys⟩
    rw [hx, hy]
  case' false.true =>
    wp_auto
    have hpos := natValue_pos ys (fun h => by have := hzy h; simp [hb] at this) hny
    have := natValue_nonneg xs
    rw [Int.sign_eq_one_of_pos (by omega)]
  case' true.false =>
    wp_auto
    have hpos := natValue_pos xs (fun h => by have := hzx h; simp [ha] at this) hnx
    have := natValue_nonneg ys
    rw [Int.sign_eq_neg_one_of_neg (by omega)]
  case' true.true =>
    wp_auto
    wp_method_call
    wp_auto
    wp_apply wp_cmp _ _ xs ys _ _ (fun _ => hnx) (fun _ => hny) $$ [$Hxs $Hys] as ⟨Hxs, Hys⟩
    rw [show x - y = -(natValue xs - natValue ys) by omega, Int.sign_neg]
    rw [show W64 (-(natValue xs - natValue ys).sign) =
      -W64 (natValue xs - natValue ys).sign by word]
  all_goals
    ihave Hp := Hpc $$ Hpn Hpa
    ihave Hq := Hqc $$ Hqn Hqa
    iapply HΦ
    isplitl [Hp Hxs Hxc]
    · iexists a, xs
      iframe
      ipureintro
      exact ⟨by simp [ha, hx], hnx, hzx⟩
    iexists b, ys
    iframe
    ipureintro
    exact ⟨by simp [hb, hy], hny, hzy⟩

theorem math.big.Int.Cmp.wp_proof
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG)) :
    math.big.Int.Cmp.spec (GF := GF) (hG := hG) :=
  math.big.Int.Cmp.wp_frac (.own 1) (.own 1) wp_cmp

end proof

end Perennial
