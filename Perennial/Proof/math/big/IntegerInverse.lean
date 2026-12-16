/- Modular inverses from the first Bézout coefficient. -/
module

public import Perennial.Proof.math.big.IntegerGcd
public import Perennial.Proof.math.big.EuclideanModulus
public import Perennial.Spec.math.big.Int__Neg

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem gcd_mod (g n : Int) : Int.gcd (g%n) n = Int.gcd g n := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd _ (Int.gcd_dvd_right _ _)
    have h := Int.dvd_add (Int.gcd_dvd_left (g%n) n)
      (Int.dvd_mul_of_dvd_left (c := g/n) (Int.gcd_dvd_right (g%n) n))
    rwa [Int.emod_add_mul_ediv] at h
  apply Int.dvd_gcd _ (Int.gcd_dvd_right _ _)
  rw [Int.emod_def]
  exact Int.dvd_sub (Int.gcd_dvd_left _ _) (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _))

def inverseInput (g n : Int) : Int := if g < 0 then g%n else g

theorem inverse_gcd (g n : Int) :
    Int.gcd (inverseInput g n.natAbs) n.natAbs = Int.gcd g n := by
  unfold inverseInput
  split
  · rw [gcd_mod]; simp [Int.gcd]
  simp [Int.gcd]

theorem inverse_bounds {g n u v : Int} (hn : 0 < n)
    (he : inverseInput g n * u + n*v = 1)
    (lo : -n ≤ u) (hi : u ≤ n) (unit : n = 1 → u = 0) :
    let z := if u < 0 then u+n else u
    0 ≤ z ∧ z < n ∧ g*z % n = 1 % n := by
  have hu : u ≠ n := by
    intro h
    have hd : n ∣ 1 := ⟨inverseInput g n + v, by grind⟩
    have := Int.eq_one_of_dvd_one (Int.le_of_lt hn) hd
    omega
  have hg : inverseInput g n % n = g % n := by
    unfold inverseInput
    split <;> simp
  have hz : (if u < 0 then u+n else u) % n = u % n := by split <;> simp
  refine ⟨by split <;> omega, by split <;> omega, ?_⟩
  rw [Int.mul_emod, hz, ← hg, ← Int.mul_emod]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.dvd_iff_emod_eq_zero.mp ⟨-v, by rw [Int.mul_neg]; omega⟩)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_cmp_one (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (p q : Loc) (x : Int) (s : GoSlice) (hx : 0 ≤ x) :
    {{ (ownInt p x ∗ q ↦□ Int'.mk false s ∗ s ↦*□ [W64 1] : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Cmp")) (Val #q))
    {{ RET #(W64 (x-1).sign); ownInt p x }} := by
  wp_start as ⟨Hp, Hq, Hs⟩
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %ws, Hp, Hw, Hc, %h⟩
  have hn : a.neg' = false := by
    by_cases hz : ws = []
    · exact h.2.2 hz
    have := natValue_pos ws hz h.2.1
    have hv := h.1
    split at hv
    · omega
    exact Bool.eq_false_iff.mpr (by assumption)
  have hv := h.1
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at hv
  wp_auto
  by_cases eq : p = q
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
  rw [decide_eq_false eq]
  wp_auto
  rw [hn]

  ihave Hq := typedPointsto_split _ _ _ $$ Hq
  simp only [TypedPointsto.typedPointstoDef]
  icases Hq with ⟨Hqn, Hqa, -⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply cmp _ _ ws [W64 1] _ _ (fun _ => h.2.1) (by simp [natNormalized]) $$ [$Hw $Hs] as ⟨Hw,-⟩
  rw [hn, hv, show natValue [W64 1] = 1 by rfl]
  wp_auto
  iapply HΦ
  unfold ownInt; iexists a,ws; iframe; ipureintro; simpa only [hv] using h

abbrev signedInverse (dg : DFrac := .own 1) (dn : DFrac := .own 1) : Prop :=
  ∀ (source : SliceArg)
    (p l m : Loc) (z g n : Int)  ,
    n ≠ 0 → (g ≤ 0 → source = none) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ argument source l g dg ∗ ownInt m n dn }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"ModInverse")) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; argument source l g dg ∗ ownInt m n dn ∗
        if Int.gcd g n = 1 then iprop(⌜ret = p⌝ ∗ ∃ x : Int, ownInt p x ∗
          ⌜0 ≤ x ∧ x < ↑n.natAbs ∧ g*x % ↑n.natAbs = 1 % (n.natAbs : Int)⌝)
        else iprop(⌜ret = null⌝ ∗ ownInt p z) }}

abbrev signedInverseFor (P : Int → Prop) (dg : DFrac := .own 1) (dn : DFrac := .own 1) : Prop :=
  ∀ (source : SliceArg)
    (p l m : Loc) (z g n : Int),
    n ≠ 0 → (g ≤ 0 → source = none) → P n.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ argument source l g dg ∗ ownInt m n dn }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"ModInverse")) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; argument source l g dg ∗ ownInt m n dn ∗
        if Int.gcd g n = 1 then iprop(⌜ret = p⌝ ∗ ∃ x : Int, ownInt p x ∗
          ⌜0 ≤ x ∧ x < ↑n.natAbs ∧ g*x % ↑n.natAbs = 1 % (n.natAbs : Int)⌝)
        else iprop(⌜ret = null⌝ ∗ ownInt p z) }}

/-- Negative arguments are normalized into private temporaries. -/
def normalizedShare (x : Int) (d : DFrac) : DFrac := if x < 0 then .own 1 else d

theorem wp_inverseSharesFor {P : Int → Prop} (dg dn : DFrac)
    (gcd : ∀ g n, integerGcdFor (GF := GF) (hG := hG) P (normalizedShare g dg) (normalizedShare n dn))
    (set : Int.Set.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (neg : Int.Neg.fracSpec (GF := GF) (hG := hG) dn)
    (reduce : ∀ (n : Int) (p q r : Loc) (x y : Int), y ≠ 0 → P y.natAbs →
      {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p 0 ∗ ownInt q x dg ∗ ownInt r y (normalizedShare n dn) }}
        (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mod")) (Val #q)) (Val #r))
      {{ RET #p; ownInt p (x%y) ∗ ownInt q x dg ∗ ownInt r y (normalizedShare n dn) }})
    (add : ∀ (n : Int) (p q r : Loc) (z x y : Int),
      {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗ ownInt r y (normalizedShare n dn) }}
        (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Add")) (Val #q)) (Val #r))
      {{ RET #p; ownInt p (x+y) ∗ ownInt q x ∗ ownInt r y (normalizedShare n dn) }}) :
    signedInverseFor (GF := GF) (hG := hG) P dg dn := fun source p l m z g n hn fg size => by
  wp_start as ⟨Hp, Hl, Hm⟩
  icases read_int m n dn $$ Hm with ⟨%b, Hm, Hret, %hb⟩
  icases readIntHeader _ _ _ $$ Hm with ⟨Hmn, Hma, Hmc⟩
  wp_auto
  ihave Hm := Hmc $$ Hmn Hma
  ihave Hm := Hret $$ Hm
  let N : Int := n.natAbs
  have fits : P N.natAbs := by rwa [show N.natAbs = n.natAbs by unfold N; omega]
  have hN : 0 < N := by unfold N; omega
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ r : Loc,
      n_ptr ↦ r ∗ ownInt r N (normalizedShare n dn) ∗ (ownInt r N (normalizedShare n dn) -∗ ownInt m n dn)))) $$ [n Hm]
  · rw [hb]
    wp_if_destruct
    · ihave Hn := ownInt_zero n2_ptr $$ n2
      ihave %hne := ownInt_ne_frac n2_ptr m _ _ dn $$ [$Hn $Hm]
      have call := neg n2_ptr m 0 n
      simp only [hne, ↓reduceIte] at call
      wp_apply call $$ [$Hm $Hn] as ⟨Hn, Hm⟩
      isplitr
      · ipureintro; rfl
      iexists n2_ptr
      rw [show N = -n by unfold N; omega]
      simp only [normalizedShare, Hif, ↓reduceIte]
      iframe n Hn
      iintro _; iframe
    isplitr
    · ipureintro; trivial
    iexists m
    rw [show N = n by unfold N; omega]
    simp only [normalizedShare, Hif, ↓reduceIte]
    iframe n Hm
    iintro H; iframe
  iintro %ret ⟨%hr, %r, n, Hn, Hm⟩
  subst ret
  icases argument.read source l g dg $$ Hl with ⟨%a, Hl, Hret, %ha⟩
  icases readIntHeader _ _ _ $$ Hl with ⟨Hln, Hla, Hlc⟩
  wp_auto
  ihave Hl := Hlc $$ Hln Hla
  ihave Hl := Hret $$ Hl
  let G := inverseInput g N
  have hG' : 0 ≤ G := by
    unfold G inverseInput
    split
    · exact Int.emod_nonneg _ (by omega)
    omega
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ n_ptr ↦ r ∗ ownInt r N (normalizedShare n dn) ∗
      ∃ q : Loc, g_ptr ↦ q ∗ argument source q G (normalizedShare g dg) ∗ (argument source q G (normalizedShare g dg) -∗ argument source l g dg)))) $$ [g n Hn Hl]
  · rw [ha]
    wp_if_destruct
    · ihave Hg := ownInt_zero g2_ptr $$ g2
      simp only [fg (by omega), argument]
      wp_apply reduce n g2_ptr l r g N (by omega) fits $$ [$Hg $Hl $Hn] as ⟨Hg, Hl, Hn⟩
      iframe n Hn
      isplitr
      · ipureintro; rfl
      iexists g2_ptr
      simp only [G, inverseInput, normalizedShare, Hif, ↓reduceIte]
      iframe g Hg
      iintro _; iframe
    iframe n Hn
    iexists l
    simp only [G, inverseInput, normalizedShare, Hif, ↓reduceIte]
    iframe g Hl
    iintro H; iframe
  iintro %ret ⟨%hr, n, Hn, %q, g, Hg, Hl⟩
  subst ret
  wp_auto
  ihave %xn := typedPointsto_not_null $$ x
  ihave Hx := ownInt_zero x_ptr $$ x
  ihave Hd := ownInt_zero d_ptr $$ d
  have fz : G = 0 ∨ N = 0 → source = none := by
    intro h; apply fg; unfold G inverseInput at h; split at h <;> omega
  have call := gcd g n source d_ptr x_ptr null q r 0 0 0 G N (by simp) fz fits
  simp only [optionalInt, xn, show ¬G < 0 by omega, ↓reduceIte] at call
  wp_apply call $$ [$Hd $Hx $Hg $Hn] as ⟨Hd, Hg, Hn, %u, %v, Hx, -, %he, %bounds, %unit, -⟩
  ihave Hl := Hl $$ Hg
  icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  wp_auto
  wp_apply wp_cmp_one cmp d_ptr one _ s (Int.natCast_nonneg _) $$ [$Hd $Hptr $Hw] as -
  have eg : Int.gcd G N = Int.gcd g n := inverse_gcd g n
  rw [eg] at he
  rw [eg]
  wp_if_destruct

  · have h1 : Int.gcd g n = 1 := by
      by_cases h : (Int.gcd g n : Int) < 1
      · rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
        word
      by_cases h' : 1 < (Int.gcd g n : Int)
      · rw [Int.sign_eq_one_of_pos (by omega)] at Hif
        word
      omega
    rw [h1, Int.natCast_one] at he
    obtain ⟨lo, hi⟩ := bounds (by omega)
    have hb := inverse_bounds (g := g) (u := u) (v := v) hN he (by omega) (by omega)
      (fun h => unit (by omega))
    icases read_int x_ptr u $$ Hx with ⟨%e, Hx, Hret, %hnx⟩
    wp_auto
    ihave Hx := Hret $$ Hx
    rw [hnx]
    ihave %px := ownInt_ne p x_ptr _ _ $$ [$Hp $Hx]
    wp_if_destruct
    · wp_apply add n p x_ptr r z u N $$ [$Hp $Hx $Hn] as ⟨Hp, -, Hn⟩
      ihave Hm := Hm $$ Hn
      iapply HΦ
      simp only [h1, ↓reduceIte]
      iframe
      ipureintro; simpa only [Hif, ↓reduceIte] using hb
    have call := set p x_ptr z u
    simp only [px, ↓reduceIte] at call
    wp_apply call $$ [$Hx $Hp] as ⟨Hp, -⟩
    ihave Hm := Hm $$ Hn
    iapply HΦ
    simp only [h1, ↓reduceIte]
    iframe
    ipureintro; simpa only [Hif, ↓reduceIte] using hb
  have h1 : Int.gcd g n ≠ 1 := by
    intro h
    apply Hif
    rw [h, Int.natCast_one, Int.sub_self, Int.sign_zero]
  ihave Hm := Hm $$ Hn
  iapply HΦ
  simp only [h1, ↓reduceIte]
  iframe

theorem wp_modInverseFor {P : Int → Prop}
    (gcd : integerGcdFor (GF := GF) (hG := hG) P)
    (qr : signedQuoRemFor (GF := GF) (hG := hG) P)
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG))
    (neg : math.big.Int.Neg.spec (GF := GF) (hG := hG))
    (addInt : math.big.Int.Add.spec (GF := GF) (hG := hG))
    (subInt : math.big.Int.Sub.spec (GF := GF) (hG := hG)) :
    signedInverseFor (GF := GF) (hG := hG) P := by
  apply wp_inverseSharesFor (.own 1) (.own 1) _ set cmp
    (by simpa [Int.Neg.fracSpec, Int.Neg.spec] using neg) _ _
  · intro g n; simpa [normalizedShare] using gcd
  · intro n p q r x y h size
    simp only [normalizedShare, ite_self]
    iintro %Φ ⟨#Hpkg, Hp, Hq, Hr⟩ HΦ
    ihave %pq := ownInt_ne p q _ _ $$ [$Hp $Hq]
    ihave %pr := ownInt_ne p r _ _ $$ [$Hp $Hr]
    ihave %ne := ownInt_ne q r _ _ $$ [$Hq $Hr]
    have call := wp_euclideanModFor qr alias_spec set addInt subInt p q r x y h size
    simp [binaryInputs, keptInputs, pq, pr, ne] at call
    wp_apply call $$ [Hp Hq Hr] as H
    · iframe Hq Hr; iexists 0; iframe
    iapply HΦ; iexact H
  · intro n p q r z x y
    simp only [normalizedShare, ite_self]
    iintro %Φ ⟨#Hpkg, Hp, Hq, Hr⟩ HΦ
    ihave %pq := ownInt_ne p q _ _ $$ [$Hp $Hq]
    ihave %pr := ownInt_ne p r _ _ $$ [$Hp $Hr]
    ihave %ne := ownInt_ne q r _ _ $$ [$Hq $Hr]
    have call := addInt p q r x y
    simp [binaryInputs, keptInputs, pq, pr, ne] at call
    wp_apply call $$ [Hp Hq Hr] as H
    · iframe Hq Hr; iexists z; iframe
    iapply HΦ; iexact H

theorem wp_modInverse
    (mul : signedMul (GF := GF) (hG := hG))
    (qr : signedQuoRem (GF := GF) (hG := hG))
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (abs : math.big.Int.Abs.spec (GF := GF) (hG := hG))
    (setU : math.big.Int.SetUint64.spec (GF := GF) (hG := hG))
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (mulW_spec : mulW.spec (GF := GF) (hG := hG))
    (sim : lehmerSimulate.spec (GF := GF) (hG := hG))
    (update : lehmerUpdate.spec (GF := GF) (hG := hG))
    (step : euclideanStep (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG))
    (neg : math.big.Int.Neg.spec (GF := GF) (hG := hG))
    (addInt : math.big.Int.Add.spec (GF := GF) (hG := hG))
    (subInt : math.big.Int.Sub.spec (GF := GF) (hG := hG))
    (copyNat : nat.set.spec (GF := GF) (hG := hG)) :
    signedInverse (GF := GF) (hG := hG) := fun source p l m z g n hn fg =>
  wp_modInverseFor (P := fun _ => True)
    (fun src p x y l m z u v a b fy fz _ =>
      wp_integerGCD mul qr set abs setU set64 cmp add sub mulW_spec sim update step
        copyNat src p x y l m z u v a b fy fz)
    (signedQuoRem.unrestricted qr) set cmp alias_spec neg addInt subInt source p l m z g n hn fg trivial

end Perennial.math.big
