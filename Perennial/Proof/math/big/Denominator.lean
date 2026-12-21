/- Scaling an integer by a rational denominator. Empty denominators mean one. -/
module

public import Perennial.Proof.math.big.ProductInputs
public import Perennial.Spec.math.big.Int__Set

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

private theorem scaled_sign (b : Bool) (xs fs rs : List w64) (x : Int)
    (hx : (x = if b then -natValue xs else natValue xs) ∧ natNormalized xs ∧ (xs = [] → b = false))
    (hf : natNormalized fs) (hne : fs ≠ [])
    (hr : natNormalized rs ∧ natValue rs = natValue xs * natValue fs) :
    (x * natValue fs = if b then -natValue rs else natValue rs) ∧
    natNormalized rs ∧ (rs = [] → b = false) := by
  refine ⟨?_, hr.1, ?_⟩
  · cases b <;> simp [hx.1, hr.2, Int.neg_mul]
  intro he
  apply hx.2.2
  apply Classical.byContradiction
  intro hn
  have h := Int.mul_pos (natValue_pos xs hn hx.2.1) (natValue_pos fs hne hf)
  rw [← hr.2, he] at h
  exact (Int.lt_irrefl 0) h

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_scaleDenomAt
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (stk : Loc) (n : w64) (p q : Loc) (z x : Int) (f : GoSlice) (fs : List w64) (dq : DFrac)
    (hf : natNormalized fs)
    (wp_mul : ∀ (s a : GoSlice) (ws xs : List w64) (dx : Option DFrac),
      sameInput dx s a ws xs → natNormalized xs → (x.natAbs : Int) = natValue xs →
      magnitudeMulAt (GF := GF) (hG := hG) stk n s a f ws xs fs dx (some dq)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack stk n ∗
        ownInt q x ∗ (if p = q then iprop(True) else ownInt p z) ∗
        f ↦*{dq} fs ∗ ownSliceCap w64 f dq }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"scaleDenom"))
        (Val #stk)) (Val #q)) (Val #f))
    {{ RET #(); optionalStack stk n ∗ ownInt p (if fs = [] then x else x * natValue fs) ∗
        (if p = q then iprop(True) else ownInt q x) ∗ f ↦*{dq} fs ∗ ownSliceCap w64 f dq }} := by
  wp_start as ⟨Hs, Hq, Hp, Hf, Hfc⟩
  ihave %lf := ownSlice_len $$ Hf
  wp_auto
  wp_if_destruct
  · wp_apply wp_Set p q z x $$ [$Hq $Hp] as ⟨Hp, Hq⟩
    iapply HΦ
    have he : fs = [] := List.length_eq_zero_iff.mp (by word)
    simp only [he, ↓reduceIte]
    iframe
  have hne : fs ≠ [] := by intro he; subst fs; simp at lf; word
  simp only [hne, ↓reduceIte]
  unfold ownInt
  icases Hq with ⟨%b, %xs, Hq, Hx, Hxc, %hx⟩
  wp_auto
  have vx : (x.natAbs : Int) = natValue xs := by
    have := natValue_nonneg xs
    rw [hx.1]; split <;> omega
  by_cases alias : p = q
  · subst p
    simp only [↓reduceIte]
    wp_method_call
    wp_auto
    have h := wp_mul b.abs' b.abs' xs xs none
      (by simp [sameInput]) hx.2.1 vx
    simp only [magnitudeMulAt, productOperand] at h
    wp_apply h $$ [$Hs $Hx $Hxc $Hf $Hfc] as %t ⟨%rs, Hs, Hz, Hc, -, ⟨Hf, Hfc⟩, %hr⟩
    iapply HΦ
    iframe Hs Hf Hfc
    iexists _, rs
    iframe
    ipureintro
    exact scaled_sign _ _ _ _ _ hx hf hne hr
  simp only [alias, ↓reduceIte]
  icases Hp with ⟨%a, %zs, Hp, Hz, Hc, -⟩
  wp_method_call
  wp_auto
  have h := wp_mul a.abs' b.abs' zs xs (some (DFrac.own 1))
    (by simp [sameInput]) hx.2.1 vx
  simp only [magnitudeMulAt, productOperand] at h
  wp_apply h $$ [$Hs $Hz $Hc $Hx $Hxc $Hf $Hfc] as %t ⟨%rs, Hs, Hz, Hc, ⟨Hx, Hxc⟩, ⟨Hf, Hfc⟩, %hr⟩
  iapply HΦ
  iframe Hs Hf Hfc
  isplitl [Hp Hz Hc]
  · iexists _, rs
    iframe
    ipureintro
    exact scaled_sign _ _ _ _ _ hx hf hne hr
  iexists b, xs
  iframe
  ipureintro; exact hx




theorem wp_scaleDenom
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_mul : magnitudeMul (GF := GF) (hG := hG))
    (stk : Loc) (n : w64) (p q : Loc) (z x : Int) (f : GoSlice) (fs : List w64) (dq : DFrac)
    (hf : natNormalized fs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalStack stk n ∗
        ownInt q x ∗ (if p = q then iprop(True) else ownInt p z) ∗
        f ↦*{dq} fs ∗ ownSliceCap w64 f dq }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"scaleDenom"))
        (Val #stk)) (Val #q)) (Val #f))
    {{ RET #(); optionalStack stk n ∗ ownInt p (if fs = [] then x else x * natValue fs) ∗
        (if p = q then iprop(True) else ownInt q x) ∗ f ↦*{dq} fs ∗ ownSliceCap w64 f dq }} :=
  wp_scaleDenomAt wp_Set stk n p q z x f fs dq hf fun s a ws xs dx ax _ _ =>
    wp_mul stk n s a f ws xs fs dx (some dq) ax (by simp [sameInput])

end Perennial.math.big
