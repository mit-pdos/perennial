/- The signed multiplication dispatcher and its public entry point. -/
module

public import Perennial.Proof.math.big.ProductInputs
public import Perennial.Proof.math.big.Fractional

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem square_value (a : Bool) (x z : Int) (hx : z = if a then -x else x) :
    z * z = x * x := by
  cases a <;> simp [hx, Int.neg_mul, Int.mul_neg]

theorem product_sign (a b : Bool) (xs ys : List w64) (x y : Int)
    (hx : x = if a then -natValue xs else natValue xs)
    (hy : y = if b then -natValue ys else natValue ys)
    (rs : List w64) (hv : natValue rs = natValue xs * natValue ys) :
    x * y = if a != b then -natValue rs else natValue rs := by
  cases a <;> cases b <;> simp [hx, hy, hv, Int.neg_mul, Int.mul_neg]

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 1800000 in
theorem wp_signedMulAt (stk : Loc) (n : w64) (p q r : Loc) (x y : Int)
    (d e : DFrac) (hd : p = q → d = .own 1) (he : p = r → e = .own 1)
    (wp_mul : q ≠ r → ∀ (s a b : GoSlice) (ws xs ys : List w64) (dx dy : Option DFrac),
      sameInput dx s a ws xs → sameInput dy s b ws ys →
      natNormalized xs → natNormalized ys → (x.natAbs : Int) = natValue xs →
      (y.natAbs : Int) = natValue ys →
      magnitudeMulAt (GF := GF) (hG := hG) stk n s a b ws xs ys dx dy)
    (wp_sqr : q = r → ∀ (s a : GoSlice) (ws xs : List w64) (dx : Option DFrac),
      sameInput dx s a ws xs → natNormalized xs → (x.natAbs : Int) = natValue xs →
      magnitudeSqrAt (GF := GF) (hG := hG) stk n s a ws xs dx) :
    signedMulAt (GF := GF) (hG := hG) stk n p q r x y d e := by
  wp_start as ⟨Hstk, H⟩
  unfold binaryInputs keptInputs ownInt
  icases H with ⟨⟨%b, %xs, Hq, Hx, Hxc, %hx⟩, Hr, Hp⟩
  wp_auto
  have vx : (x.natAbs : Int) = natValue xs := by
    have := natValue_nonneg xs
    rw [hx.1]; split <;> omega
  by_cases same : q = r
  · subst r
    simp only [↓reduceIte, or_self, or_true, decide_true]
    icases Hr with %he
    subst y
    specialize wp_sqr rfl
    wp_auto
    by_cases alias : p = q
    · subst p
      specialize hd rfl; subst d
      simp only [↓reduceIte]
      wp_auto
      wp_method_call
      wp_auto
      have h := wp_sqr b.abs' b.abs' xs xs none (by simp [sameInput]) hx.2.1 vx
      simp only [magnitudeSqrAt,productOperand] at h
      wp_apply h $$ [$Hstk $Hx $Hxc] as %a ⟨%rs, Hstk, Hz, Hc, -, %hr⟩
      iapply HΦ
      iframe Hstk
      isplitl
      · iexists _, rs
        iframe
        ipureintro
        exact ⟨(square_value _ _ _ hx.1).trans hr.2.symm, hr.1, fun _ => rfl⟩
      ipureintro; trivial
    simp only [ite_eq_right alias]
    icases Hp with ⟨%z, %a, %zs, Hp, Hz, Hc, -⟩
    icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
    wp_auto
    wp_method_call
    wp_auto
    have h := wp_sqr a.abs' b.abs' zs xs (some d) (by simp [sameInput]) hx.2.1 vx
    simp only [magnitudeSqrAt,productOperand] at h
    wp_apply h
      $$ [$Hstk $Hz $Hc $Hx $Hxc] as %t ⟨%rs, Hstk, Hz, Hc, ⟨Hx, Hxc⟩, %hr⟩
    ihave Hq := Hqc $$ Hqn Hqa
    iapply HΦ
    iframe Hstk
    isplitl [Hp Hz Hc]
    · iexists _, rs
      iframe
      ipureintro
      exact ⟨(square_value _ _ _ hx.1).trans hr.2.symm, hr.1, fun _ => rfl⟩
    isplitl
    · iexists b, xs
      iframe
      ipureintro; exact hx
    ipureintro; trivial
  simp only [same, ↓reduceIte, decide_false, _root_.or_false]
  icases Hr with ⟨%c, %ys, Hr, Hy, Hyc, %hy⟩
  wp_auto
  have vy : (y.natAbs : Int) = natValue ys := by
    have := natValue_nonneg ys
    rw [hy.1]; split <;> omega
  by_cases hpq : p = q
  · subst p
    specialize hd rfl; subst d
    simp only [same, ↓reduceIte, _root_.true_or]
    icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
    wp_auto
    wp_method_call
    wp_auto
    have h := wp_mul same b.abs' b.abs' c.abs' xs xs ys none (some e)
      (by simp [sameInput]) (by simp [sameInput]) hx.2.1 hy.2.1 vx vy
    simp only [magnitudeMulAt,productOperand] at h
    wp_apply h $$ [$Hstk $Hx $Hxc $Hy $Hyc] as %t ⟨%rs, Hstk, Hz, Hc, -, ⟨Hy, Hyc⟩, %hv⟩
    ihave %lr := ownSlice_len $$ Hz
    have sign := product_sign _ _ _ _ _ _ hx.1 hy.1 rs hv.2
    wp_if_destruct
    all_goals
      ihave Hr := Hrc $$ Hrn Hra
      iapply HΦ
      iframe Hstk
      isplitr [Hr Hy Hyc]
      · iexists _, rs
        iframe
        ipureintro
        first
        | exact ⟨sign, hv.1, by intro he; rw [he, List.length_nil] at lr; exfalso; word⟩
        | have he : rs = [] := List.eq_nil_of_length_eq_zero (by word)
          simp [he, natValue] at sign
          exact ⟨by simpa [he, natValue] using sign, hv.1, fun _ => rfl⟩
      isplitr
      · ipureintro; trivial
      iexists c, ys
      iframe
      ipureintro; exact hy
  simp only [hpq, ↓reduceIte, _root_.false_or]
  by_cases hpr : p = r
  · subst p
    specialize he rfl; subst e
    simp only [↓reduceIte]
    icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
    wp_auto
    wp_method_call
    wp_auto
    have h := wp_mul same c.abs' b.abs' c.abs' ys xs ys (some d) none
      (by simp [sameInput]) (by simp [sameInput]) hx.2.1 hy.2.1 vx vy
    simp only [magnitudeMulAt,productOperand] at h
    wp_apply h $$ [$Hstk $Hy $Hyc $Hx $Hxc] as %t ⟨%rs, Hstk, Hz, Hc, ⟨Hx, Hxc⟩, -, %hv⟩
    ihave %lr := ownSlice_len $$ Hz
    have sign := product_sign _ _ _ _ _ _ hx.1 hy.1 rs hv.2
    wp_if_destruct
    all_goals
      ihave Hq := Hqc $$ Hqn Hqa
      iapply HΦ
      iframe Hstk
      isplitr [Hq Hx Hxc]
      · iexists _, rs
        iframe
        ipureintro
        first
        | exact ⟨sign, hv.1, by intro he; rw [he, List.length_nil] at lr; exfalso; word⟩
        | have he : rs = [] := List.eq_nil_of_length_eq_zero (by word)
          simp [he, natValue] at sign
          exact ⟨by simpa [he, natValue] using sign, hv.1, fun _ => rfl⟩
      isplitl
      · iexists b, xs
        iframe
        ipureintro; exact hx
      ipureintro; trivial
  simp only [ite_eq_right hpr]
  icases Hp with ⟨%z, %a, %zs, Hp, Hz, Hc, -⟩
  icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
  icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
  wp_auto
  wp_method_call
  wp_auto
  have h := wp_mul same a.abs' b.abs' c.abs' zs xs ys (some d) (some e)
    (by simp [sameInput]) (by simp [sameInput]) hx.2.1 hy.2.1 vx vy
  simp only [magnitudeMulAt,productOperand] at h
  wp_apply h $$ [$Hstk $Hz $Hc $Hx $Hxc $Hy $Hyc]
    as %t ⟨%rs, Hstk, Hz, Hc, ⟨Hx, Hxc⟩, ⟨Hy, Hyc⟩, %hv⟩
  ihave %lr := ownSlice_len $$ Hz
  have sign := product_sign _ _ _ _ _ _ hx.1 hy.1 rs hv.2
  wp_if_destruct
  all_goals
    ihave Hq := Hqc $$ Hqn Hqa
    ihave Hr := Hrc $$ Hrn Hra
    iapply HΦ
    iframe Hstk
    isplitl [Hp Hz Hc]
    · iexists _, rs
      iframe
      ipureintro
      first
      | exact ⟨sign, hv.1, by intro he; rw [he, List.length_nil] at lr; exfalso; word⟩
      | have he : rs = [] := List.eq_nil_of_length_eq_zero (by word)
        simp [he, natValue] at sign
        exact ⟨by simpa [he, natValue] using sign, hv.1, fun _ => rfl⟩
    isplitl [Hq Hx Hxc]
    · iexists b, xs
      iframe
      ipureintro; exact hx
    iexists c, ys
    iframe
    ipureintro; exact hy

theorem wp_signedMul
    (wp_mul : magnitudeMul (GF := GF) (hG := hG))
    (wp_sqr : magnitudeSqr (GF := GF) (hG := hG)) :
    signedMul (GF := GF) (hG := hG) := fun stk n p q r x y =>
  wp_signedMulAt stk n p q r x y (.own 1) (.own 1) (fun _ => rfl) (fun _ => rfl)
    (fun _ s a b ws xs ys dx dy ax ay _ _ _ _ => wp_mul stk n s a b ws xs ys dx dy ax ay)
    (fun _ s a ws xs dx ax _ _ => wp_sqr stk n s a ws xs dx ax)

theorem wp_publicMulAt (p q r : Loc) (x y : Int) (d e : DFrac)
    (wp_mul : signedMulAt (GF := GF) (hG := hG) null (W64 0) p q r x y d e) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y d e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mul")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x * y) ∗ keptInputs p q r x y d e }} := by
  wp_start as H
  wp_auto
  have h := wp_mul
  simp only [signedMulAt,optionalStack, ↓reduceIte] at h
  wp_apply h $$ [$H] as ⟨-, H⟩
  iapply HΦ; iexact H

theorem wp_publicMul (wp_mul : signedMul (GF := GF) (hG := hG))
    (p q r : Loc) (x y : Int) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mul")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x * y) ∗ keptInputs p q r x y }} :=
  wp_publicMulAt p q r x y (.own 1) (.own 1) (wp_mul null (W64 0) p q r x y)

end Perennial.math.big
