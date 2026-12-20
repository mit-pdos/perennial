/-
The proof of `math/big.Int.CmpAbs`.
-/
module

public import Perennial.Spec.math.big.Int__CmpAbs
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

theorem math.big.Int.CmpAbs.wp_frac (dq dr : DFrac)
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG)) :
    math.big.Int.CmpAbs.fracSpec (GF := GF) (hG := hG) dq dr := fun p q x y => by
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
    wp_method_call
    wp_auto
    obtain ⟨f, hf⟩ := split_share dq
    have halves : (a.abs' ↦*{dq} xs : IProp GF) ⊣⊢
        a.abs' ↦*{f} xs ∗ a.abs' ↦*{f} xs := by
      rw [hf]
      exact (ownSlice_dfractional _ _).dfractional _ _
    icases halves.1 $$ Hxs with ⟨Hx, Hy⟩
    wp_apply wp_cmp _ _ xs xs _ _ (fun _ => hnx) (fun _ => hnx) $$ [$Hx $Hy] as Hxs
    ihave Hxs := halves.2 $$ Hxs
    simp only [Int.sub_self, Int.sign_zero]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    isplitl [Hp Hxs Hxc]
    · iexists a, xs
      iframe
      ipureintro
      exact ⟨hx, hnx, hzx⟩
    ipureintro
    trivial
  simp only [ite_eq_right he]
  icases Hq with ⟨%b, %ys, Hq, Hys, Hyc, %hy, %hny, %hzy⟩
  icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_cmp _ _ xs ys _ _ (fun _ => hnx) (fun _ => hny) $$ [$Hxs $Hys] as ⟨Hxs, Hys⟩
  have ax : (x.natAbs : _root_.Int) = natValue xs := by
    have := natValue_nonneg xs
    split at hx <;> omega
  have ay : (y.natAbs : _root_.Int) = natValue ys := by
    have := natValue_nonneg ys
    split at hy <;> omega
  rw [ax, ay]
  ihave Hp := Hpc $$ Hpn Hpa
  ihave Hq := Hqc $$ Hqn Hqa
  iapply HΦ
  isplitl [Hp Hxs Hxc]
  · iexists a, xs
    iframe
    ipureintro
    exact ⟨hx, hnx, hzx⟩
  iexists b, ys
  iframe
  ipureintro
  exact ⟨hy, hny, hzy⟩

theorem math.big.Int.CmpAbs.wp_proof
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG)) :
    math.big.Int.CmpAbs.spec (GF := GF) (hG := hG) :=
  math.big.Int.CmpAbs.wp_frac (.own 1) (.own 1) wp_cmp

end proof

end Perennial
