/-
The proof of `math/big.Int.Lsh`.
-/
module

public import Perennial.Spec.math.big.Int__Lsh
public import Perennial.Spec.math.big.nat__lsh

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

theorem math.big.Int.Lsh.wp_proof
    (wp_lsh : math.big.nat.lsh.spec (GF := GF) (hG := hG)) :
    math.big.Int.Lsh.spec (GF := GF) (hG := hG) := fun p q z x u => by
  wp_start as ⟨Hq, Hp⟩
  unfold ownInt
  icases Hq with ⟨%b, %xs, Hq, Hxs, Hxc, %hx, %nx, %zx⟩
  have result (rs : List w64) (hr : natNormalized rs ∧ natValue rs = natValue xs * 2 ^ u.toNat) :
      (x <<< u.toNat = if b.neg' then -natValue rs else natValue rs) ∧
      natNormalized rs ∧ (rs = [] → b.neg' = false) := by
    refine ⟨?_, hr.1, ?_⟩
    · rw [hx, Int.shiftLeft_eq, hr.2]
      split
      · exact Int.neg_mul _ _
      rfl
    intro he
    apply zx
    apply Classical.byContradiction
    intro h
    have hp := Int.mul_pos (natValue_pos xs h nx)
      (show (0 : _root_.Int) < 2 ^ u.toNat from Int.pow_pos (by decide))
    rw [← hr.2, he] at hp
    exact absurd hp (by decide)
  by_cases he : p = q
  · subst q
    simp only [↓reduceIte]
    wp_auto
    wp_method_call
    wp_auto
    have h := wp_lsh b.abs' b.abs' xs xs none u (by simp [sameInput]) nx
    simp only [operand] at h
    wp_apply h $$ [Hxs Hxc] as %r ⟨%rs, Hr, Hrc, -, -, %hr⟩
    · iframe
    iapply HΦ
    iframe Hp
    iexists _, rs
    iframe
    ipureintro
    exact result rs hr
  simp only [ite_eq_right he]
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, -⟩
  wp_auto
  wp_method_call
  wp_auto
  have h := wp_lsh a.abs' b.abs' ws xs (some (DFrac.own 1)) u (by simp [sameInput]) nx
  simp only [operand] at h
  wp_apply h $$ [$Hws $Hwc $Hxs] as %r ⟨%rs, Hr, Hrc, -, Hxs, %hr⟩
  iapply HΦ
  isplitl [Hp Hr Hrc]
  · iexists _, rs
    iframe
    ipureintro
    exact result rs hr
  iexists b, xs
  iframe
  ipureintro
  exact ⟨hx, nx, zx⟩

end proof

end Perennial
