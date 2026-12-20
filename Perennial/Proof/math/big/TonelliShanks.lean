/- Verification of the general modular square-root loop. -/
module

public import Perennial.Proof.math.big.TonelliState
public import Perennial.Proof.math.big.DirectRoots
public import Perennial.Spec.math.big.Int__SetBit

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem jacobi_reduce {p : Int} (hp : ResidueLaws p) (x : Int) :
    jacobiSymbol (x%p) p = jacobiSymbol x p := by
  have := hp.large
  simp only [jacobiSymbol,show ¬p < 0 by omega,false_and,↓reduceIte,Int.one_mul,
    show (p.natAbs : Int) = p by omega]
  conv => lhs; rw [jacobiPositive]
  conv => rhs; rw [jacobiPositive]
  simp only [Int.emod_emod]

/-- A first nonresidue found by scanning from two cannot be a repeat modulo p. -/
theorem first_nonresidue_bound {p n : Int} (hp : ResidueLaws p)
    (prev : ∀ i, 2 ≤ i → i < n → jacobiSymbol i p ≠ -1)
    (hn : jacobiSymbol n p = -1) : n < p + 2 := by
  have := hp.large
  apply Int.lt_of_not_ge
  intro h
  apply prev (n-p) (by omega) (by omega)
  rw [← jacobi_reduce hp, Int.sub_emod_right, jacobi_reduce hp, hn]

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev tonelliFor (P : Int → Prop) : Prop :=
  ∀ (dst src prime : Loc) (z x p : Int), ResidueLaws p → jacobiSymbol x p = 1 →
    0 ≤ x ∧ x < p → P (2*p) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt dst z ∗ ownInt src x ∗ ownInt prime p }}
      (App (App (Val (dst @!! go.GoType.PointerType Int'.ty @!! go!"modSqrtTonelliShanks"))
        (Val #src)) (Val #prime))
    {{ RET #dst; ownInt src x ∗ ownInt prime p ∗ ∃ y : Int, ownInt dst y ∗
        ⌜0 ≤ y ∧ y < p ∧ y^2 % p = x % p⌝ }}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem wp_tonelli {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (exp : rootPower (GF := GF) (hG := hG) P)
    (mul : rootProduct (GF := GF) (hG := hG) P)
    (mod : signedModFor (GF := GF) (hG := hG) P)
    (jac : jacobiArgsFor (GF := GF) (hG := hG) P none none)
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (setBit : math.big.Int.SetBit.spec (GF := GF) (hG := hG))
    (dst src prime : Loc) (z x p : Int) (hp : ResidueLaws p) (hx : jacobiSymbol x p = 1)
    (range : 0 ≤ x ∧ x < p) (size : P (2*p)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt dst z ∗ ownInt src x ∗ ownInt prime p }}
      (App (App (Val (dst @!! go.GoType.PointerType Int'.ty @!! go!"modSqrtTonelliShanks"))
        (Val #src)) (Val #prime))
    {{ RET #dst; ownInt src x ∗ ownInt prime p ∗ ∃ y : Int, ownInt dst y ∗
        ⌜0 ≤ y ∧ y < p ∧ y^2 % p = x % p⌝ }} := by
  wp_start as ⟨Hz,Hx,Hp⟩
  icases big_of_init $$ Hpkg with ⟨⟨%o, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  have pp := hp.large
  have odd := hp.odd
  have sm := down (p.natAbs : Int) _ (by omega) size
  have sp := down p _ (by omega) size
  have rem (a : Int) : P ((a%p).natAbs : Int) := by
    have := Int.emod_nonneg a (by omega : p ≠ 0)
    have := Int.emod_lt_of_pos a (by omega : 0 < p)
    exact down _ _ (by omega) size
  wp_auto
  ihave Hs := ownInt_zero s_ptr $$ s
  ihave H := arithmetic_copy_one s_ptr prime one p 0 o $$ [$Hs $Hp $Hptr $Hw]
  wp_apply wp_sub_framed cmp add sub s_ptr prime one p 1 (ownInt prime p) $$ [$H] as ⟨Hs,Hp⟩
  iunfold ownInt at Hs
  icases Hs with ⟨%v,%ws,Hs,Hws,Hwc,%hs⟩
  ihave %bound := words_bound _ _ _ $$ Hws
  ihave %len := ownSlice_len $$ Hws
  unfold maxAddr at bound
  have hv : natValue ws = p-1 := by have := power_magnitude hs.1; omega
  wp_method_call
  wp_auto
  wp_apply trailing v.abs' ws (DFrac.own 1) hs.2.1 $$ [$Hws] as %e ⟨Hws,%he⟩
  rw [hv] at he
  have eq : e.toNat = (p-1).trailingZeros := by word
  have eb : (p-1).trailingZeros < 2^63 := by
    have lt := natValue_lt_radix ws
    change natValue ws < ((2 : Int)^64)^ws.length at lt
    rw [← Int.pow_mul,hv] at lt
    have h : (p-1).trailingZeros < 64*ws.length := by
      apply Nat.lt_of_not_ge; intro h
      have le : (2 : Int)^(64*ws.length) ≤ 2^(p-1).trailingZeros := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
      have dvd := Int.two_pow_trailingZeros_dvd (show p-1 ≠ 0 by omega)
      have := Int.le_of_dvd (by omega : 0 < p-1) dvd
      omega
    word
  ihave Hs : ownInt s_ptr (p-1) $$ [Hs Hws Hwc]
  · unfold ownInt; iexists v,ws; iframe; ipureintro; exact hs
  have shift := rsh s_ptr s_ptr 0 (p-1) e
  simp only [↓reduceIte,eq] at shift
  wp_apply shift $$ [$Hs] as ⟨Hs,-⟩
  ihave Hn := ownInt_zero n_ptr $$ n
  wp_apply set64 n_ptr 0 (W64 2) $$ [$Hn] as Hn
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ p_ptr ↦ prime ∗ ownInt prime p ∗
    ∃ n : Int, ownInt n_ptr n ∗ ⌜jacobiSymbol n p = -1 ∧ 2 ≤ n ∧ n < p+2⌝))) $$ [p Hp Hn]
  · ihave HI : (∃ n : Int, "Hn" ∷ ownInt n_ptr n ∗ "Hp" ∷ ownInt prime p ∗
        "p" ∷ p_ptr ↦ prime ∗
        "%prev" ∷ ⌜2 ≤ n ∧ ∀ i, 2 ≤ i → i < n → jacobiSymbol i p ≠ -1⌝ : IProp GF) $$ [p Hp Hn]
    · iexists (sint.Z (W64 2)); iframe; ipureintro; exact ⟨by word, fun i hi lt => by exfalso; word⟩
    wp_for HI
    have call := jac n_ptr prime n p odd sm
    simp only [argument] at call
    wp_apply call $$ [$Hn $Hp] as ⟨Hn,Hp⟩
    wp_if_destruct

    · ihave H := arithmetic_one n_ptr one n o $$ [$Hn $Hptr $Hw]
      wp_apply wp_add_framed cmp add sub n_ptr n_ptr one n 1 iprop(True) $$ [$H] as ⟨Hn,-⟩
      wp_for_post
      iexists (n+1); iframe; ipureintro
      refine ⟨by omega, ?_⟩
      intro i hi lt
      by_cases eq : i = n
      · subst i
        intro he
        rw [he,decide_eq_true rfl] at Hif
        exact absurd (GoGlobalContext.intoVal_inj_bool Hif) (by decide)
      exact prev.2 i hi (by omega)
    have ne : W64 (jacobiSymbol n p) = W64 (-1) := by
      by_cases he : W64 (jacobiSymbol n p) = W64 (-1)
      · exact he
      exact False.elim (Hif (by rw [decide_eq_false he]; rfl))
    rw [decide_eq_true ne,ite_eq_left (decide_eq_true (show (#!true) = #false from rfl))]
    iframe Hp p
    iexists n; iframe; ipureintro
    have found : jacobiSymbol n p = -1 := by have := jacobi_range n p; word
    exact ⟨found,prev.1,first_nonresidue_bound hp prev.2 found⟩
  iintro %ret ⟨%hr,p,Hp,%n,Hn,%hn,%low,%high⟩
  subst ret
  wp_auto
  ihave Hy := ownInt_zero y_ptr $$ y
  ihave Hb := ownInt_zero b_ptr $$ b
  ihave Hg := ownInt_zero g_ptr $$ g
  ihave Ht := ownInt_zero t_ptr $$ t
  let s := (p-1) >>> (p-1).trailingZeros
  have hspos : 0 < s := (tonelli_factor hp).2.1
  ihave H := arithmetic_copy_one y_ptr s_ptr one s 0 o $$ [$Hy $Hs $Hptr $Hw]
  wp_apply wp_add_framed cmp add sub y_ptr s_ptr one s 1 (ownInt s_ptr s) $$ [$H] as ⟨Hy,Hs⟩
  have half := rsh y_ptr y_ptr 0 (s+1) (W64 1)
  simp only [↓reduceIte] at half
  wp_apply half $$ [$Hy] as ⟨Hy,-⟩
  rw [Int.shiftRight_eq_div_pow]
  have first := exp y_ptr src y_ptr prime ((s+1)/2) x ((s+1)/2) p (by omega) (by omega)
    odd (down _ _ (by omega) size) sp
  simp only [exponentSlot,↓reduceIte] at first
  wp_apply first $$ [$Hy $Hx $Hp] as ⟨Hy,Hx,-,Hp⟩
  ihave %bs := ownInt_ne b_ptr s_ptr _ _ $$ [$Hb $Hs]
  ihave %gs := ownInt_ne g_ptr s_ptr _ _ $$ [$Hg $Hs]
  have second := exp b_ptr src s_ptr prime 0 x s p (by omega) (by omega)
    odd (down _ _ (by omega) size) sp
  have third := exp g_ptr n_ptr s_ptr prime 0 n s p (by omega) (by omega)
    odd (down _ _ (by omega) size) sp
  simp only [exponentSlot,bs,gs,↓reduceIte] at second third
  wp_apply second $$ [$Hb $Hx $Hs $Hp] as ⟨Hb,Hx,Hs,Hp⟩
  wp_apply third $$ [$Hg $Hn $Hs $Hp] as ⟨Hg,-,-,Hp⟩

  ihave HI : (∃ (y b g t : Int) (r : w64), "Hy" ∷ ownInt y_ptr y ∗ "Hb" ∷ ownInt b_ptr b ∗
      "Hg" ∷ ownInt g_ptr g ∗ "Ht" ∷ ownInt t_ptr t ∗ "r" ∷ r_ptr ↦ r ∗
      "p" ∷ p_ptr ↦ prime ∗ "Hp" ∷ ownInt prime p ∗
      "%st" ∷ ⌜TonelliState p x y b g r.toNat ∧ P g.natAbs⌝ : IProp GF) $$ [Hy Hb Hg Ht r p Hp]
  · iexists (x^((s+1)/2).toNat % p),(x^s.toNat%p),(n^s.toNat%p),(0:Int),e
    iframe; ipureintro; rw [eq]; exact ⟨tonelli_start hp hx hn eb,rem _⟩
  wp_for HI
  have sg := st.2
  have st := st.1
  ihave %tb := ownInt_ne t_ptr b_ptr _ _ $$ [$Ht $Hb]
  have copy := set t_ptr b_ptr t b
  simp only [tb,↓reduceIte] at copy
  wp_apply copy $$ [$Hb $Ht] as ⟨Ht,Hb⟩
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ p_ptr ↦ prime ∗ ownInt prime p ∗
    ownInt t_ptr 1 ∗ ∃ m : w64, m_ptr ↦ m ∗ ⌜OrderSearch p b 1 r.toNat m.toNat⌝))) $$ [p Hp Ht m]
  · ihave HJ : (∃ (a : Int) (m : w64), "Ht" ∷ ownInt t_ptr a ∗ "m" ∷ m_ptr ↦ m ∗
        "p" ∷ p_ptr ↦ prime ∗ "Hp" ∷ ownInt prime p ∗ "%search" ∷ ⌜OrderSearch p b a r.toNat m.toNat⌝ :
        IProp GF) $$ [Ht m p Hp]
    · iexists b,W64 0; iframe; ipureintro; exact st.first
    wp_for HJ
    have ha : 0 ≤ a := by rw [search.value]; exact Int.emod_nonneg _ (by omega)
    wp_apply wp_cmp_one cmp t_ptr one a o ha $$ [$Ht $Hptr $Hw] as Ht
    wp_if_destruct
    · have ne : a ≠ 1 := by
        intro he
        rw [he,Int.sub_self,Int.sign_zero,decide_eq_true rfl] at Hif
        exact absurd (GoGlobalContext.intoVal_inj_bool Hif) (by decide)
      have sq := mul t_ptr t_ptr t_ptr a a (fun _ => rfl)
        (by rw [search.value]; exact rem _)
      simp only [binaryInputs,keptInputs,_root_.or_self,↓reduceIte] at sq
      wp_apply sq $$ [$Ht] as ⟨Ht,-⟩
      · ipureintro; exact ⟨trivial,trivial⟩
      ihave %tp := ownInt_ne t_ptr prime _ _ $$ [$Ht $Hp]
      have reduce := mod t_ptr t_ptr prime (a*a) p (by omega) sm
      simp only [binaryInputs,keptInputs,tp,_root_.or_self,_root_.true_or,↓reduceIte] at reduce
      wp_apply reduce $$ [$Ht $Hp] as ⟨Ht,-,Hp⟩
      wp_for_post
      iexists (a*a%p),(m+W64 1)
      iframe; ipureintro
      have := search.bound
      rw [show (m+W64 1).toNat = m.toNat+1 by word]
      exact st.next search ne
    have he : a = 1 := by
      by_cases h : a < 1
      · rw [Int.sign_eq_neg_one_of_neg (by omega),decide_eq_false (by decide)] at Hif
        exact False.elim (Hif rfl)
      by_cases g : 1 < a
      · rw [Int.sign_eq_one_of_pos (by omega),decide_eq_false (by decide)] at Hif
        exact False.elim (Hif rfl)
      omega
    subst a
    rw [Int.sub_self,Int.sign_zero,decide_eq_true rfl,
      ite_eq_left (decide_eq_true (show (#!true) = #false from rfl))]
    iframe p Hp Ht
    iexists m; iframe; ipureintro; exact search
  iintro %ret ⟨%hr,p,Hp,Ht,%m,m,%search⟩
  subst ret
  wp_auto
  wp_if_destruct
  · ihave %dy := ownInt_ne dst y_ptr _ _ $$ [$Hz $Hy]
    have doneCopy := set dst y_ptr z y
    simp only [dy,↓reduceIte] at doneCopy
    wp_apply doneCopy $$ [$Hy $Hz] as ⟨Hz,-⟩
    wp_for_post
    iapply HΦ; iframe Hx Hp
    iexists y; iframe; ipureintro
    exact ⟨st.yr.1,st.yr.2,st.finish search⟩
  have pos : 0 < m.toNat := by word
  have lt := search.bound
  have bound := st.bound
  let i := r-m-W64 1
  have ie : i.toNat = r.toNat-m.toNat-1 := by unfold i; word
  wp_apply set64 t_ptr 1 (W64 0) $$ [$Ht] as Ht
  rw [show sint.Z (W64 0) = 0 from rfl]
  have bit := setBit t_ptr t_ptr 0 0 i (W64 1) (by unfold i; word) (by decide)
  simp only [↓reduceIte] at bit
  wp_apply bit $$ [$Ht] as ⟨%k,Ht,-,%hk⟩
  have kpow : k = 2^i.toNat := writesBit_zero hk
  have gen := exp t_ptr g_ptr t_ptr prime k g k p
    (by rw [kpow]; exact Int.pow_nonneg (by decide)) (by omega) odd sg sp
  simp only [exponentSlot,↓reduceIte] at gen
  wp_apply gen $$ [$Ht $Hg $Hp] as ⟨Ht,Hg,-,Hp⟩


  let a := g ^ k.toNat % p
  ihave %gt := ownInt_ne g_ptr t_ptr _ _ $$ [$Hg $Ht]
  ihave %gp := ownInt_ne g_ptr prime _ _ $$ [$Hg $Hp]
  ihave %yt := ownInt_ne y_ptr t_ptr _ _ $$ [$Hy $Ht]
  ihave %yp := ownInt_ne y_ptr prime _ _ $$ [$Hy $Hp]
  ihave %bg := ownInt_ne b_ptr g_ptr _ _ $$ [$Hb $Hg]
  ihave %bp := ownInt_ne b_ptr prime _ _ $$ [$Hb $Hp]
  have sq := mul g_ptr t_ptr t_ptr a a (fun _ => rfl) (rem _)
  have mulY := mul y_ptr y_ptr t_ptr y a (fun h => (yt h).elim) (rem _)
  have mulB := mul b_ptr b_ptr g_ptr b (a*a%p) (fun h => (bg h).elim) (rem _)
  have modG := mod g_ptr g_ptr prime (a*a) p (by omega) sm
  have modY := mod y_ptr y_ptr prime (y*a) p (by omega) sm
  have modB := mod b_ptr b_ptr prime (b*(a*a%p)) p (by omega) sm
  simp only [binaryInputs,keptInputs,gt,gp,yt,yp,bg,bp,_root_.or_self,_root_.or_true,
    _root_.true_or,↓reduceIte] at sq mulY mulB modG modY modB
  wp_apply sq $$ [Ht Hg] as ⟨Hg,Ht,-⟩
  · iframe Ht; isplitr; · ipureintro; trivial
    iexists g; iframe
  wp_apply modG $$ [$Hg $Hp] as ⟨Hg,-,Hp⟩
  wp_apply mulY $$ [$Hy $Ht] as ⟨Hy,-,Ht⟩
  wp_apply modY $$ [$Hy $Hp] as ⟨Hy,-,Hp⟩
  wp_apply mulB $$ [$Hb $Hg] as ⟨Hb,-,Hg⟩
  wp_apply modB $$ [$Hb $Hp] as ⟨Hb,-,Hp⟩
  wp_for_post
  iframe
  iexists (y*a%p),(b*(a*a%p)%p),(a*a%p),a,m
  iframe
  ipureintro
  unfold a
  rw [kpow,Int.toNat_pow_of_nonneg (by decide),ie]
  exact ⟨st.step hp search pos,rem _⟩

end Perennial.math.big
