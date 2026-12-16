/- Signed exponentiation and its two entry points. -/
module

public import Perennial.Proof.math.big.ExponentAlias
public import Perennial.Proof.math.big.Karatsuba

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

structure PowerBound (P : Int → Prop) (x y n : Int) : Prop where
  base : 0 ≤ y → P x.natAbs
  modulus : P n.natAbs
  power : n = 0 → 0 ≤ y → ∀ e ≤ y.natAbs, P ((x.natAbs : Int)^e)

theorem PowerBound.unrestricted (x y n : Int) :
    PowerBound (fun _ => True) x y n :=
  ⟨by simp, trivial, by simp⟩

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

def powerModulus (m : Loc) (n : Int) : IProp GF :=
  if m = null then iprop(⌜n = 0⌝) else ownInt m n

def powerOutput (p ret : Loc) (z x y n : Int) : IProp GF :=
  if y < 0 ∧ n ≠ 0 ∧ Int.gcd x n ≠ 1 then iprop(⌜ret = null⌝ ∗ ownInt p z)
  else iprop(⌜ret = p⌝ ∗ ∃ r : Int, ownInt p r ∗ ⌜powerResult x y n r⌝)

abbrev signedPower : Prop :=
  ∀ (p q l m : Loc) (z x y n : Int) (slow : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ powerModulus m n }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"exp"))
        (Val #q)) (Val #l)) (Val #m)) (Val #slow))
    {{ (ret : Loc), RET #ret; ownInt q x ∗ exponentSlot p l z y ∗ powerModulus m n ∗ powerOutput p ret z x y n }}

abbrev signedPowerFor (P : Int → Prop) : Prop :=
  ∀ (p q l m : Loc) (z x y n : Int) (slow : Bool), PowerBound P x y n →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ powerModulus m n }}
      (App (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"exp"))
        (Val #q)) (Val #l)) (Val #m)) (Val #slow))
    {{ (ret : Loc), RET #ret; ownInt q x ∗ exponentSlot p l z y ∗ powerModulus m n ∗ powerOutput p ret z x y n }}

omit package_sem in
private theorem read_modulus (m : Loc) (n : Int) (nn : n ≠ 0) :
    (ownInt m n : IProp GF) ⊢ ∃ c : Int', m ↦ c ∗ (m ↦ c -∗ ownInt m n) ∗ ⌜c.abs'.len ≠ W64 0⌝ := by
  unfold ownInt
  iintro ⟨%c,%ms,Hm,Hms,Hmc,%hm⟩
  ihave %lm := ownSlice_len $$ Hms
  iexists c; iframe Hm
  isplitl
  · iintro Hm; iexists c,ms; iframe; ipureintro; exact hm
  ipureintro
  intro he
  have he := List.eq_nil_of_length_eq_zero (show ms.length = 0 by word)
  have := power_magnitude hm.1
  rw [he,natValue] at this
  omega

set_option maxHeartbeats 4000000 in
theorem wp_signedPowerFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (power : magnitudePowerFor (GF := GF) (hG := hG) P)
    (inverse : signedInverseFor (GF := GF) (hG := hG) P)
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG)) :
    signedPowerFor (GF := GF) (hG := hG) P := fun p q l m z x y n slow size => by
  wp_start as ⟨Hp,Hq,Hl,Hm⟩
  iunfold ownInt at Hq
  icases Hq with ⟨%a,%xs,Hq,Hx,Hxc,%hx⟩
  icases exponent_sign p l z y $$ [$Hp $Hl] with ⟨%b,Hl,Hret,%hb⟩
  wp_auto
  icases Hret $$ Hl with ⟨Hp,Hl⟩
  rw [hb]
  by_cases early : y < 0 ∧ n = 0
  · rw [decide_eq_true early.1]
    wp_auto
    wp_bind (If (Val _) _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #true⌝ ∗ powerModulus m n))) $$ [Hm m]
    · unfold powerModulus
      wp_if_destruct
      · iframe
      rw [ite_eq_right Hif]
      unfold ownInt
      icases Hm with ⟨%c,%ms,Hm,Hms,Hmc,%hm⟩
      ihave %lm := ownSlice_len $$ Hms
      have he : ms = [] := by
        by_cases he : ms = []
        · exact he
        have := natValue_pos _ he hm.2.1
        have := power_magnitude hm.1
        omega
      wp_auto
      rw [decide_eq_true (show c.abs'.len = W64 0 by rw [he] at lm; simp at lm; word)]
      isplitr; · ipureintro; rfl
      iexists c,ms; iframe; ipureintro; exact hm
    iintro %ret ⟨%hr,Hm⟩
    subst ret
    wp_auto
    wp_apply set64 p z (W64 1) $$ [$Hp] as Hp
    iapply HΦ
    iframe Hl Hm
    isplitl [Hq Hx Hxc]
    · unfold ownInt; iexists a,xs; iframe; ipureintro; exact hx
    unfold powerOutput
    rw [ite_eq_right (by simp [early.2])]
    isplitr; · ipureintro; rfl
    iexists (sint.Z (W64 1)); iframe; ipureintro; simp [powerResult,early.1,early.2]
  have pos : y < 0 → n ≠ 0 := fun h hn => early ⟨h,hn⟩
  ihave %nonzero : ⌜n ≠ 0 → m ≠ null⌝ $$ [Hm]
  · unfold powerModulus
    by_cases h : m = null
    · rw [ite_eq_left h]; icases Hm with %hn; ipureintro; simp [hn]
    ipureintro; exact fun _ => h
  by_cases bad : y < 0 ∧ n ≠ 0 ∧ Int.gcd x n ≠ 1
  · have hn := nonzero bad.2.1
    rw [decide_eq_true bad.1]
    wp_auto
    rw [decide_eq_false hn]
    iunfold powerModulus at Hm
    rw [ite_eq_right hn]
    icases read_modulus m n bad.2.1 $$ Hm with ⟨%c,Hm,Hrestore,%ne⟩
    wp_auto
    rw [decide_eq_false ne]
    wp_auto
    wp_alloc tmp as Htmp
    wp_auto
    ihave Htmp := ownInt_zero tmp $$ Htmp
    ihave Hq : ownInt q x $$ [Hq Hx Hxc]
    · unfold ownInt; iexists a,xs; iframe; ipureintro; exact hx
    ihave Hm := Hrestore $$ Hm
    have inv := inverse none tmp q m 0 x n bad.2.1 (by simp) size.modulus
    simp only [argument, ite_eq_right bad.2.2] at inv
    wp_apply inv $$ [$Htmp $Hq $Hm] as %ret ⟨Hq,Hm,%hr,-⟩
    subst ret
    wp_auto
    iapply HΦ
    unfold powerOutput powerModulus
    rw [ite_eq_left bad, ite_eq_right hn]
    iframe; ipureintro; rfl
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ powerModulus m n ∗ m_ptr ↦ m ∗
      x_ptr ↦ q ∗ ∃ (u : Int') (s : GoSlice) (ws : List w64), q ↦ u ∗ xWords_ptr ↦ s ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
        ⌜u.neg' = decide (x < 0) ∧ natNormalized ws ∧ powerBase x y n (natValue ws)⌝ ∗
        (q ↦ u ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) -∗ ownInt q x))))
    $$ [Hm m x Hq Hx Hxc xWords]
  · wp_if_destruct
    · have nn := pos Hif
      have hn := nonzero nn
      have cop : Int.gcd x n = 1 := by
        by_cases he : Int.gcd x n = 1
        · exact he
        exact False.elim (bad ⟨Hif,nn,he⟩)
      rw [decide_eq_false hn]
      unfold powerModulus
      rw [ite_eq_right hn]
      icases read_modulus m n nn $$ Hm with ⟨%c,Hm,Hrestore,%ne⟩
      wp_auto
      rw [decide_eq_false ne]
      wp_auto
      wp_alloc tmp as Htmp
      wp_auto
      ihave %ht := typedPointsto_not_null $$ Htmp
      ihave Htmp := ownInt_zero tmp $$ Htmp
      ihave Hq : ownInt q x $$ [Hq Hx Hxc]
      · unfold ownInt; iexists a,xs; iframe; ipureintro; exact hx
      ihave Hm := Hrestore $$ Hm
      have inv := inverse none tmp q m 0 x n nn (by simp) size.modulus
      simp only [argument, cop, ↓reduceIte] at inv
      wp_apply inv $$ [$Htmp $Hq $Hm] as %ret ⟨Hq,Hm,%hr,%v,Htmp,%hv⟩
      subst ret
      rw [decide_eq_false ht]
      iunfold ownInt at Htmp
      icases Htmp with ⟨%t,%ts,Htmp,Ht,Htc,%h⟩
      wp_auto
      icases read_int q x $$ Hq with ⟨%u,Hq,Hback,%hu⟩
      iframe Hm m x
      isplitr; · ipureintro; rfl
      iexists u,t.abs',ts
      iframe Hq xWords Ht Htc
      isplitr
      · ipureintro
        have eq := power_magnitude h.1
        rw [show natValue ts = v by omega]
        exact ⟨hu,h.2.1,by simp [powerBase,Hif,nn,hv.1,hv.2.1,hv.2.2]⟩
      iintro ⟨Hq,-,-⟩; iapply Hback $$ Hq
    iframe Hm m x
    iexists a,a.abs',xs
    iframe Hq xWords Hx Hxc
    isplitr
    · ipureintro
      refine ⟨negative_iff _ _ _ hx.1 ?_,hx.2.1,by simp [powerBase,Hif,power_magnitude hx.1]⟩
      intro h
      exact natValue_pos _ (fun he => by have := hx.2.2 he; simp [h] at this) hx.2.1
    iintro ⟨Hq,Hx,Hxc⟩
    unfold ownInt; iexists a,xs; iframe; ipureintro; exact hx
  iintro %ret ⟨%hr,Hm,m,x,%u,%s,%ws,Hq,xWords,Hw,Hwc,%hu,Hback⟩
  subst ret
  ihave %diff : ⌜m ≠ null → p ≠ m⌝ $$ [Hp Hm]
  · unfold powerModulus
    by_cases nil : m = null
    · ipureintro; simp [nil]
    rw [ite_eq_right nil]
    ihave %ne := ownInt_ne p m _ _ $$ [$Hp $Hm]
    ipureintro; exact fun _ => ne
  icases exponent_words p l z y s $$ [$Hp $Hl] with ⟨%v,%ys,Hl,%hy,Hread⟩
  have vy := hy.2
  wp_auto
  icases Hread $$ Hl with ⟨%d,%ds,Hp,Hd,Hdc,Hbuf⟩
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ p ∗ p ↦ d ∗ d.abs' ↦* ds ∗ ownSliceCap w64 d.abs' (DFrac.own 1) ∗
      ∃ (t : GoSlice) (ms : List w64), mWords_ptr ↦ t ∗ t ↦* ms ∗
        ⌜natNormalized ms ∧ natValue ms = (n.natAbs : Int)⌝ ∗ (t ↦* ms -∗ powerModulus m n))))
    $$ [Hp Hd Hdc z Hm mWords m]
  · by_cases nil : m = null
    · rw [decide_eq_true nil]
      wp_auto
      unfold powerModulus
      rw [ite_eq_left nil]
      icases Hm with %hn
      iframe z Hp Hd Hdc
      isplitr; · ipureintro; rfl
      iexists slice.nil,[]
      iframe mWords
      isplitr; · iapply ownSlice_nil
      isplitr; · ipureintro; simp [natNormalized,natValue,hn]
      iintro _; ipureintro; exact hn
    rw [decide_eq_false nil]
    unfold powerModulus
    rw [ite_eq_right nil]
    unfold ownInt
    icases Hm with ⟨%c,%ms,Hm,Hms,Hmc,%hm⟩
    ihave %sep := apart_owned d.abs' c.abs' ds ms (DFrac.own 1) $$ [$Hd $Hdc $Hms $Hmc]
    wp_auto
    rw [decide_eq_false (diff nil)]
    wp_auto
    wp_apply alias_spec d.abs' c.abs'
    wp_if_destruct
    · exact absurd Hif sep
    iframe z Hp Hd Hdc
    iexists c.abs',ms
    iframe mWords Hms
    isplitr
    · ipureintro; exact ⟨hm.2.1,power_magnitude hm.1⟩
    iintro Hms; iexists c,ms; iframe; ipureintro; exact hm
  iintro %ret ⟨%hr,z,Hp,Hd,Hdc,%t,%ms,mWords,Hms,%hm,Hmod⟩
  subst ret
  icases Hbuf $$ [$Hd $Hdc] with ⟨Hbuf,Hy,Hyc,Hret⟩
  ihave %ly := ownSlice_len $$ Hy
  wp_auto
  wp_method_call
  wp_auto
  have bound : BinaryBound P (natValue ws) (natValue ms) (natValue ys).toNat := by
    rw [hm.2,hy.2,Int.toNat_natCast]
    have base := hu.2.2
    unfold powerBase at base
    split at base
    · exact ⟨down _ _ (Int.le_of_lt base.2.2.1) size.modulus, size.modulus,
        fun h => absurd (by omega) base.1⟩
    rw [base]
    exact ⟨size.base (by omega),size.modulus,fun h => size.power (by omega) (by omega)⟩
  have call := power null (W64 0) d.abs' s v.abs' t ds ws ys ms
    (DFrac.own 1) (DFrac.own 1) (DFrac.own 1) slow hu.2.1 hy.1 hm.1 bound
  simp only [optionalStack, ↓reduceIte] at call
  wp_apply call $$ [$Hbuf $Hw $Hwc $Hy $Hyc $Hms] as
    %r ⟨%rs,-,Hr,Hrc,Hw,Hwc,Hy,Hyc,Hms,%h⟩

  ihave %lr := ownSlice_len $$ Hr
  ihave %lm := ownSlice_len $$ Hms
  have rpos : sint.Z (W64 0) < sint.Z r.len ↔ 0 < natValue rs := by
    by_cases he : rs = []
    · rw [he,natValue]; simp [he] at lr; word
    have := natValue_pos _ he h.1
    have := List.length_pos_iff.mpr he
    word
  have mpos : sint.Z (W64 0) < sint.Z t.len ↔ n ≠ 0 := by
    have := hm.2
    by_cases he : ms = []
    · rw [he,natValue] at this; simp [he] at lm; word
    have := natValue_pos _ he hm.1
    have := List.length_pos_iff.mpr he
    word
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (powerNegative x y (natValue rs)))⌝ ∗
    q ↦ u ∗ v.abs' ↦* ys))) $$ [Hq x yWords Hy]
  · wp_if_destruct
    · have pr := rpos.mp Hif
      rw [hu.1]
      wp_if_destruct
      · have neg := Hif
        wp_if_destruct
        · have ne : ys ≠ [] := by intro he; simp [he] at ly; word
          obtain ⟨a',tail,rfl⟩ := List.exists_cons_of_ne_nil ne
          rw [ite_eq_left (by word)]
          wp_apply wp_load_slice_index v.abs' (sint.Z (W64 0)) (a'::tail) (DFrac.own 1)
            a' (by decide) $$ [Hy] as Hy
          · iframe; ipureintro; rfl
          iframe; ipureintro
          have eq := low_word_mod_two a' tail
          have iff : a' &&& W64 1 = W64 1 ↔ powerNegative x y (natValue rs) := by
            unfold powerNegative; word
          by_cases odd : powerNegative x y (natValue rs)
          · rw [decide_eq_true odd, decide_eq_true (iff.mpr odd)]
          rw [decide_eq_false odd, decide_eq_false (mt iff.mp odd)]
        have he := List.eq_nil_of_length_eq_zero (show ys.length = 0 by word)
        rw [he,natValue] at vy
        rw [decide_eq_false (show ¬powerNegative x y (natValue rs) by unfold powerNegative; omega)]
        iframe; ipureintro; rfl
      rw [decide_eq_false (show ¬powerNegative x y (natValue rs) by unfold powerNegative; omega)]
      iframe; ipureintro; rfl
    rw [decide_eq_false (show ¬powerNegative x y (natValue rs) by unfold powerNegative; omega)]
    iframe; ipureintro; rfl
  iintro %ret ⟨%hr,Hq,Hy⟩
  subst ret
  ihave Hq := Hback $$ [$Hq $Hw $Hwc]
  ihave Hl := Hret $$ [$Hy $Hyc]
  have eq : natValue rs = natValue ws ^ y.natAbs % n.natAbs := by
    rw [h.2,hy.2,hm.2,Int.toNat_natCast]
  have out := power_signed hu.2.2 eq (natValue_nonneg rs)
  wp_auto
  wp_if_destruct
  · have pr := Hif.1
    rw [ite_eq_left Hif] at out
    wp_if_destruct
    · have nn := mpos.mp Hif
      have lt : natValue rs < natValue ms := by
        rw [eq, hm.2]
        have := Int.emod_lt (natValue ws ^ y.natAbs) (show (n.natAbs : Int) ≠ 0 by omega)
        omega
      wp_method_call
      wp_auto
      have diff := sub r t r rs ms rs (some (DFrac.own 1)) none (by simp [sameInput])
        (by simp [sameInput]) hm.1 h.1 (by omega)
      simp only [operand] at diff
      wp_apply diff $$ [$Hr $Hrc $Hms] as %ans ⟨%anss,Hr,Hrc,-,Hms,-,%ha⟩
      ihave Hm := Hmod $$ Hms
      iapply HΦ; iframe Hq Hl Hm
      unfold powerOutput
      rw [ite_eq_right bad]
      isplitr; · ipureintro; rfl
      iexists (natValue anss)
      isplitl
      · unfold ownInt; iexists _,anss; iframe
        ipureintro; exact ⟨rfl,ha.1,fun _ => rfl⟩
      ipureintro
      rw [← hm.2, Int.neg_emod, ite_eq_right (show ¬natValue ms ∣ natValue rs by
        intro hd; have := Int.le_of_dvd pr hd; omega),
        Int.emod_eq_of_lt (by omega) lt, show ((natValue ms).natAbs : Int) = natValue ms by omega,
        ← ha.2] at out
      exact out
    have hn : n = 0 := by have := mt mpos.mpr Hif; omega
    rw [hn,Int.natAbs_zero,Int.natCast_zero,Int.emod_zero] at out
    ihave Hm := Hmod $$ Hms
    iapply HΦ; iframe Hq Hl Hm
    unfold powerOutput
    rw [ite_eq_right bad]
    isplitr; · ipureintro; rfl
    iexists (-natValue rs)
    isplitl
    · unfold ownInt; iexists _,rs; iframe
      ipureintro
      exact ⟨rfl,h.1,fun he => by rw [he,natValue] at pr; omega⟩
    ipureintro; rwa [hn]
  rw [ite_eq_right Hif,eq,Int.emod_emod,← eq] at out
  ihave Hm := Hmod $$ Hms
  iapply HΦ; iframe Hq Hl Hm
  unfold powerOutput
  rw [ite_eq_right bad]
  isplitr; · ipureintro; rfl
  iexists (natValue rs)
  isplitl
  · unfold ownInt; iexists _,rs; iframe
    ipureintro; exact ⟨rfl,h.1,fun _ => rfl⟩
  ipureintro; exact out

theorem wp_signedPower
    (power : ∀ limit, magnitudePower (GF := GF) (hG := hG) limit)
    (inverse : signedInverse (GF := GF) (hG := hG))
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG)) :
    signedPower (GF := GF) (hG := hG) :=
  fun p q l m z x y n slow =>
    wp_signedPowerFor (P := fun _ => True) (by simp)
      (fun ptr sn s a b c ws xs ys ms dx dy dm slow nx ny nm _ =>
        power ((natValue ms).toNat+1) ptr sn s a b c ws xs ys ms dx dy dm slow nx ny nm (by omega))
      (fun src p l m z g n hn fg _ => inverse src p l m z g n hn fg)
      set64 sub alias_spec p q l m z x y n slow (PowerBound.unrestricted _ _ _)

theorem wp_ExpFor {P : Int → Prop} (exp : signedPowerFor (GF := GF) (hG := hG) P)
    (p q l m : Loc) (z x y n : Int) (size : PowerBound P x y n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ powerModulus m n }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Exp"))
        (Val #q)) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; ownInt q x ∗ exponentSlot p l z y ∗ powerModulus m n ∗ powerOutput p ret z x y n }} := by
  wp_start as ⟨Hp,Hq,Hl,Hm⟩
  wp_auto
  wp_apply exp p q l m z x y n false size $$ [$Hp $Hq $Hl $Hm] as %ret H
  iapply HΦ; iframe

theorem wp_Exp (exp : signedPower (GF := GF) (hG := hG))
    (p q l m : Loc) (z x y n : Int) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ powerModulus m n }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Exp"))
        (Val #q)) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; ownInt q x ∗ exponentSlot p l z y ∗ powerModulus m n ∗ powerOutput p ret z x y n }} :=
  wp_ExpFor (P := fun _ => True)
    (fun p q l m z x y n slow _ => exp p q l m z x y n slow)
    p q l m z x y n (PowerBound.unrestricted _ _ _)

theorem wp_expSlowFor {P : Int → Prop} (exp : signedPowerFor (GF := GF) (hG := hG) P)
    (p q l m : Loc) (z x y n : Int) (size : PowerBound P x y n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ powerModulus m n }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"expSlow"))
        (Val #q)) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; ownInt q x ∗ exponentSlot p l z y ∗ powerModulus m n ∗ powerOutput p ret z x y n }} := by
  wp_start as ⟨Hp,Hq,Hl,Hm⟩
  wp_auto
  wp_apply exp p q l m z x y n true size $$ [$Hp $Hq $Hl $Hm] as %ret H
  iapply HΦ; iframe

theorem wp_expSlow (exp : signedPower (GF := GF) (hG := hG))
    (p q l m : Loc) (z x y n : Int) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ powerModulus m n }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"expSlow"))
        (Val #q)) (Val #l)) (Val #m))
    {{ (ret : Loc), RET #ret; ownInt q x ∗ exponentSlot p l z y ∗ powerModulus m n ∗ powerOutput p ret z x y n }} :=
  wp_expSlowFor (P := fun _ => True)
    (fun p q l m z x y n slow _ => exp p q l m z x y n slow)
    p q l m z x y n (PowerBound.unrestricted _ _ _)

end Perennial.math.big
