/- The multiplicative loop in Int.Binomial. -/
module

public import Perennial.Proof.math.big.Binomial
public import Perennial.Spec.math.big.Int__Mul
public import Perennial.Spec.math.big.Int__Quo
public import Perennial.Proof.math.big.SavedDivisor
public import Perennial.Proof.math.big.Arithmetic
public import Perennial.Spec.math.big.Int__Sub
public import Perennial.Spec.math.big.Int__SetInt64
public import Perennial.Spec.math.big.Int__Cmp

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_set_one (wp_set : nat.set.spec (GF := GF) (hG := hG))
    (p q : Loc) (z : Int) (s : GoSlice) :
    {{ (ownInt p z ∗ q ↦□ Int'.mk false s ∗ s ↦*□ [W64 1] : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Set")) (Val #q))
    {{ RET #p; ownInt p 1 }} := by
  wp_start as ⟨Hp, Hq, Hs⟩
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %ws, Hp, Hw, Hwc, -⟩
  wp_auto
  by_cases h : p = q
  · subst q
    ihave Hp := typedPointsto_split _ _ _ $$ Hp
    ihave Hq := typedPointsto_split _ _ _ $$ Hq
    simp only [TypedPointsto.typedPointstoDef]
    icases Hp with ⟨Hp, -⟩
    icases Hq with ⟨Hq, -⟩
    simp only [typedPointsto_unseal, typedPointstoWrap, typedPointstoDef_heap]
    icases Hp with ⟨Hp, -⟩
    icases Hq with ⟨Hq, -⟩
    icombine Hp Hq gives %hc
    exact absurd (DFrac.valid_own_op hc.1) (by simp)
  simp only [h, decide_false, Bool.not_false]
  ihave Hq := typedPointsto_split _ _ _ $$ Hq
  simp only [TypedPointsto.typedPointstoDef]
  icases Hq with ⟨Hqn, Hqa, -⟩
  wp_auto
  wp_method_call
  wp_auto
  have call := wp_set a.abs' ws s [W64 1] (some DFrac.discard) (by simp [sameInput]) a.abs' rfl rfl
  simp only [operand] at call
  wp_apply call $$ [$Hw $Hwc $Hs] as %r ⟨Hr, Hrc, -, -⟩
  iapply HΦ
  unfold ownInt
  iexists _, [W64 1]
  iframe
  ipureintro
  exact ⟨rfl, by simp [natNormalized], fun _ => rfl⟩

theorem wp_binomial
    (mul : math.big.Int.Mul.spec (GF := GF) (hG := hG))
    (div : math.big.Int.Quo.spec (GF := GF) (hG := hG))
    (wp_set : nat.set.spec (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : nat.sub.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG))
    (wp_Cmp : math.big.Int.Cmp.spec (GF := GF) (hG := hG))
    (wp_SetInt64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (p : Loc) (z0 : Int) (n k : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z0 }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Binomial")) (Val #n)) (Val #k))
    {{ RET #p; ownInt p (binomial (sint.Z n) (sint.Z k)) }} := by
  wp_start as Hp
  wp_auto
  unfold binomial
  wp_if_destruct
  · wp_apply wp_SetInt64 p z0 (W64 0) $$ Hp as Hp
    rw [ite_eq_left Hif]
    iapply HΦ; iframe
  rw [ite_eq_right Hif]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ n_ptr ↦ n ∗ ∃ j : w64, k_ptr ↦ j ∗
    ⌜(sint.Z j).toNat ≤ (sint.Z n).toNat ∧
      choose (sint.Z n).toNat (sint.Z j).toNat = choose (sint.Z n).toNat (sint.Z k).toNat⌝))) $$ [n k]
  · wp_if_destruct
    · iframe n
      iexists n-k
      iframe
      ipureintro; exact reduce_binomial n k (by omega) Hif
    iframe n
    iexists k
    iframe
    ipureintro; exact ⟨by omega, rfl⟩
  iintro %ret ⟨%hr, n, %j, k, %hj, %he⟩
  subst ret
  icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  wp_auto
  ihave HN := ownInt_zero N_ptr $$ N
  ihave HK := ownInt_zero K_ptr $$ K
  ihave Ht := ownInt_zero t_ptr $$ t
  ihave Hi := ownInt_zero i_ptr $$ i
  wp_apply wp_SetInt64 N_ptr 0 n $$ HN as HN
  wp_apply wp_SetInt64 K_ptr 0 j $$ HK as HK
  wp_apply wp_set_one wp_set p one z0 s $$ [$Hp $Hptr $Hw] as Hp
  ihave HI : (∃ (m : Nat) (v : Int), "Hp" ∷ ownInt p (choose (sint.Z n).toNat m) ∗
      "Hi" ∷ ownInt i_ptr m ∗ "Ht" ∷ ownInt t_ptr v ∗ "HN" ∷ ownInt N_ptr (sint.Z n) ∗
      "HK" ∷ ownInt K_ptr (sint.Z j) ∗ "z" ∷ z_ptr ↦ p ∗
      "%hm" ∷ ⌜m ≤ (sint.Z j).toNat⌝ : IProp GF) $$ [Hp Hi Ht HN HK z]
  · iexists 0, 0
    rw [choose]
    iframe
    ipureintro; exact Nat.zero_le _
  wp_for HI
  ihave %hik := ownInt_ne _ _ _ _ $$ [$Hi $HK]
  have cmp := wp_Cmp i_ptr K_ptr m (sint.Z j)
  simp only [ite_eq_right hik] at cmp
  wp_apply cmp $$ [$Hi $HK] as ⟨Hi, HK⟩
  by_cases lt : (m : Int) < sint.Z j
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]
    rw [if_decide_bool_eq_true, decide_eq_true (show sint.Z (W64 (-1)) < sint.Z (W64 0) by decide), ite_eq_left rfl]
    wp_auto
    ihave %hni := ownInt_ne _ _ _ _ $$ [$HN $Hi]
    ihave %htn := ownInt_ne _ _ _ _ $$ [$Ht $HN]
    ihave %hti := ownInt_ne _ _ _ _ $$ [$Ht $Hi]
    have sub := wp_Sub t_ptr N_ptr i_ptr (sint.Z n) m
    simp only [binaryInputs, keptInputs, hni, htn, hti, ↓reduceIte, _root_.false_or] at sub
    wp_apply sub $$ [HN Hi Ht] as ⟨Ht, HN, Hi⟩
    · iframe HN Hi
      iexists v; iframe
    icases adjust_inputs p t_ptr _ _ $$ [$Hp $Ht] with ⟨H, Hback⟩
    wp_apply mul p p t_ptr _ (sint.Z n - (m:Int)) $$ [$H] as ⟨Hp, Hkept⟩
    ihave Ht := Hback $$ Hkept
    ihave Hi := arithmetic_one i_ptr one _ s $$ [$Hi $Hptr $Hw]
    wp_apply wp_add_framed wp_cmp wp_add wp_sub i_ptr i_ptr one _ 1 iprop(True)
      $$ [$Hi] as ⟨Hi, -⟩
    icases adjust_inputs p i_ptr _ _ $$ [$Hp $Hi] with ⟨H, Hback⟩
    wp_apply div p p i_ptr _ (m+1) (by omega) $$ [$H] as ⟨Hp, Hkept⟩
    ihave Hi := Hback $$ Hkept
    wp_for_post
    iframe
    iexists m+1, (sint.Z n - m)
    have step := choose_quotient (sint.Z n).toNat m (by omega)
    rw [show ((sint.Z n).toNat : Int) = sint.Z n by omega] at step
    rw [step, Int.natCast_add, Int.natCast_one]
    iframe
    ipureintro; omega
  have eq : m = (sint.Z j).toNat := by omega
  have h : ¬sint.Z (W64 ((m : Int) - sint.Z j).sign) < sint.Z (W64 0) := by
    by_cases h : sint.Z j = (m : Int)
    · rw [h, Int.sub_self]; decide
    rw [Int.sign_eq_one_of_pos (by omega)]; decide
  rw [if_decide_bool_eq_true, decide_eq_false h, ite_eq_right (by decide), ite_eq_left (decide_eq_true rfl)]
  wp_auto
  rw [eq, he]
  iapply HΦ
  iframe



end Perennial.math.big
