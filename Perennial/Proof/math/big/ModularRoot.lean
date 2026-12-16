/- The Jacobi test and dispatch in Int.ModSqrt. -/
module

public import Perennial.Proof.math.big.EulerCriterion
public import Perennial.Proof.math.big.TonelliShanks
public import Perennial.Spec.math.big.Int__Cmp

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem jacobi_nonsquare {p x : Int} (hp : ResidueLaws p) (hx : jacobiSymbol x p = -1) :
    ∀ y : Int, y^2%p ≠ x%p := by
  intro y he
  have large := hp.large
  have odd := hp.odd
  have neg : (-1:Int)%p = p-1 := by
    rw [Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt (by omega) (by omega)]
  have h := pow_congr_mod he ((p-1)/2).toNat
  rw [← Int.pow_mul,Nat.mul_comm,Int.pow_mul,pow_congr_mod (hp.euler y),hp.euler x,hx,neg] at h
  have := jacobi_range y p
  have sq : jacobiSymbol y p ^ 2 = 0 ∨ jacobiSymbol y p ^ 2 = 1 := by
    have : jacobiSymbol y p = -1 ∨ jacobiSymbol y p = 0 ∨ jacobiSymbol y p = 1 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  rcases sq with hsq | hsq <;> rw [hsq,Int.emod_eq_of_lt (by decide) (by omega)] at h <;> omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev modularRootFor (P : Int → Prop) : Prop :=
  ∀ (dst src prime : Loc) (z x p : Int), OddPrime p → P (2*p) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt dst z ∗ ownInt src x ∗ ownInt prime p }}
      (App (App (Val (dst @!! go.GoType.PointerType Int'.ty @!! go!"ModSqrt"))
        (Val #src)) (Val #prime))
    {{ (ret : Loc), RET #ret; ownInt src x ∗ ownInt prime p ∗
      if ret = null then iprop(ownInt dst z ∗ ⌜∀ y : Int, y^2%p ≠ x%p⌝)
      else iprop(⌜ret = dst⌝ ∗ ∃ y : Int, ownInt dst y ∗ ⌜0 ≤ y ∧ y < p ∧ y^2 % p = x % p⌝) }}

set_option maxHeartbeats 4000000 in
theorem wp_modularRootFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (three : root3For (GF := GF) (hG := hG) P)
    (five : root5For (GF := GF) (hG := hG) P)
    (general : tonelliFor (GF := GF) (hG := hG) P)
    (mod : signedModFor (GF := GF) (hG := hG) P)
    (jac : jacobiArgsFor (GF := GF) (hG := hG) P none none)
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (compare : math.big.Int.Cmp.spec (GF := GF) (hG := hG)) :
    modularRootFor (GF := GF) (hG := hG) P := fun dst src prime z x p primeP size => by
  have hp := primeP.residues
  wp_start as ⟨Hz,Hx,Hp⟩
  have pp := hp.large
  ihave %nz : ⌜dst ≠ null⌝ $$ [Hz]
  · unfold ownInt; icases Hz with ⟨%a,%as1,Hz,-⟩; iapply typedPointsto_not_null $$ Hz
  wp_auto
  have sm := down (p.natAbs : Int) _ (by omega) size
  have rangeX : 0 ≤ x%p ∧ x%p < p := ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have symbol := jac src prime x p hp.odd sm
  simp only [argument] at symbol
  wp_apply symbol $$ [$Hx $Hp] as ⟨Hx,Hp⟩
  have range := jacobi_range x p
  wp_if_destruct
  · have neg : jacobiSymbol x p = -1 := by word
    iapply HΦ; rw [ite_eq_left rfl]; iframe; ipureintro; exact jacobi_nonsquare hp neg
  wp_if_destruct
  · have zero : jacobiSymbol x p = 0 := by word
    wp_apply set64 dst z (W64 0) $$ [$Hz] as Hz
    iapply HΦ; rw [ite_eq_right nz]; iframe Hx Hp
    isplitr; · ipureintro; rfl
    iexists (sint.Z (W64 0)); iframe; ipureintro
    rw [hp.zero _ zero,show sint.Z (W64 0) = 0 from rfl]
    exact ⟨by decide,by omega,by simp [Int.pow_succ]⟩
  have pos : jacobiSymbol x p = 1 := by word
  rw [pos,decide_eq_true rfl]
  icases read_int src x $$ Hx with ⟨%v,Hx,Hret,%hv⟩
  wp_auto
  ihave Hx := Hret $$ Hx
  ihave %sp := ownInt_ne src prime _ _ $$ [$Hx $Hp]
  have call := compare src prime x p
  simp only [sp,↓reduceIte] at call
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ p_ptr ↦ prime ∗ ownInt prime p ∗
      ∃ q : Loc, x_ptr ↦ q ∗ ownInt q (x%p) ∗ (ownInt q (x%p) -∗ ownInt src x)))) $$ [p x Hx Hp]
  · wp_bind (If (Val _) (Val _) _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (x < 0 ∨ p ≤ x))⌝ ∗
      p_ptr ↦ prime ∗ x_ptr ↦ src ∗ ownInt src x ∗ ownInt prime p))) $$ [p x Hx Hp]
    · rw [hv]
      wp_if_destruct
      · rw [decide_eq_true (show x < 0 ∨ p ≤ x from .inl Hif)]; iframe; ipureintro; rfl
      wp_apply call $$ [$Hx $Hp] as ⟨Hx,Hp⟩
      iframe; ipureintro
      by_cases h : x < p
      · rw [Int.sign_eq_neg_one_of_neg (by omega),decide_eq_false (by decide),
          decide_eq_false (by omega)]
      by_cases he : x = p
      · rw [he,Int.sub_self,Int.sign_zero,decide_eq_true (by decide),decide_eq_true (by omega)]
      rw [Int.sign_eq_one_of_pos (by omega),decide_eq_true (by decide),decide_eq_true (by omega)]
    iintro %ret ⟨%hr,p,x,Hx,Hp⟩
    subst ret
    wp_if_destruct
    · wp_alloc q as Hq
      wp_auto
      ihave Hq := ownInt_zero q $$ Hq
      ihave %qs := ownInt_ne q src _ _ $$ [$Hq $Hx]
      ihave %qp := ownInt_ne q prime _ _ $$ [$Hq $Hp]
      have emod := mod q src prime x p (by omega) sm
      simp only [binaryInputs,keptInputs,sp,qs,qp,_root_.or_self,↓reduceIte] at emod
      wp_apply emod $$ [Hq Hx Hp] as ⟨Hq,Hx,Hp⟩
      · iframe Hx Hp; iexists (0:Int); iframe
      iframe p Hp
      isplitr; · ipureintro; rfl
      iexists q; iframe x Hq; iintro _; iframe
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    iframe p Hp
    iexists src; iframe x Hx; iintro Hx; iframe
  iintro %ret ⟨%hr,p,Hp,%q,x,Hq,Hret⟩
  subst ret
  icases read_low prime p (by omega) $$ Hp with ⟨%pv,%w,%ws,Hp,Hws,Hclose,%hws⟩
  have pw : natValue (w::ws) = p := by omega
  wp_auto
  rw [ite_eq_left hws.2]
  wp_apply wp_load_slice_index pv.abs' (sint.Z (W64 0)) (w::ws) (DFrac.own 1) w hws.2.1
    $$ [Hws] as Hws
  · iframe; ipureintro; rfl
  wp_if_destruct
  · have h := of_decide_eq_true Hif.symm
    have h3 : p%4 = 3 := by rw [← pw,natValue]; word
    ihave Hp := Hclose $$ [$Hp $Hws]
    wp_apply three dst q prime z (x%p) p (by omega) hp.odd rangeX size
      $$ [$Hz $Hq $Hp] as ⟨Hz,Hq,Hp⟩
    ihave Hx := Hret $$ Hq
    iapply HΦ; rw [ite_eq_right nz]; iframe Hx Hp
    isplitr; · ipureintro; rfl
    iexists (root3 (x%p) p); iframe; ipureintro
    refine ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),?_⟩
    rw [root3_square _ p (by omega) h3 (by rw [hp.euler,jacobi_reduce hp,pos]),Int.emod_emod]
  rw [ite_eq_left hws.2]
  wp_apply wp_load_slice_index pv.abs' (sint.Z (W64 0)) (w::ws) (DFrac.own 1) w hws.2.1
    $$ [Hws] as Hws
  · iframe; ipureintro; rfl
  ihave Hp := Hclose $$ [$Hp $Hws]
  wp_if_destruct
  · have h := of_decide_eq_true Hif.symm
    have h5 : p%8 = 5 := by rw [← pw,natValue]; word
    wp_apply five dst q prime z (x%p) p (by omega) hp.odd rangeX size
      $$ [$Hz $Hq $Hp] as ⟨Hz,Hq,Hp⟩
    ihave Hx := Hret $$ Hq
    iapply HΦ; rw [ite_eq_right nz]; iframe Hx Hp
    isplitr; · ipureintro; rfl
    iexists (root5 (x%p) p); iframe; ipureintro
    refine ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega),?_⟩
    rw [root5_square _ p (by omega) h5 (by rw [hp.euler,jacobi_reduce hp,pos])
      (by rw [hp.euler,hp.two h5]),Int.emod_emod]
  wp_apply general dst q prime z
    (x%p) p hp (by rw [jacobi_reduce hp,pos]) rangeX size $$ [$Hz $Hq $Hp] as ⟨Hq,Hp,%y,Hz,%hy⟩
  ihave Hx := Hret $$ Hq
  iapply HΦ; rw [ite_eq_right nz]; iframe Hx Hp
  isplitr; · ipureintro; rfl
  iexists y; iframe; ipureintro; rwa [Int.emod_emod] at hy


theorem wp_modularRoot
    (exp : signedPower (GF := GF) (hG := hG))
    (mul : signedMul (GF := GF) (hG := hG))
    (mod : signedMod (GF := GF) (hG := hG))
    (jac : jacobi (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (lsh : math.big.Int.Lsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (set64 : math.big.Int.SetInt64.spec (GF := GF) (hG := hG))
    (setBit : math.big.Int.SetBit.spec (GF := GF) (hG := hG))
    (compare : math.big.Int.Cmp.spec (GF := GF) (hG := hG))
    (dst src prime : Loc) (z x p : Int) (primeP : OddPrime p) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt dst z ∗ ownInt src x ∗ ownInt prime p }}
      (App (App (Val (dst @!! go.GoType.PointerType Int'.ty @!! go!"ModSqrt"))
        (Val #src)) (Val #prime))
    {{ (ret : Loc), RET #ret; ownInt src x ∗ ownInt prime p ∗
      if ret = null then iprop(ownInt dst z ∗ ⌜∀ y : Int, y^2%p ≠ x%p⌝)
      else iprop(⌜ret = dst⌝ ∗ ∃ y : Int, ownInt dst y ∗ ⌜0 ≤ y ∧ y < p ∧ y^2 % p = x % p⌝) }} :=
  let power : rootPower (GF := GF) (hG := hG) (fun _ => True) :=
    fun p q l m z x y n hy hn _ _ _ => wp_powerMod exp p q l m z x y n hy hn
  let product : rootProduct (GF := GF) (hG := hG) (fun _ => True) :=
    fun p q r x y _ _ => wp_publicMul mul p q r x y
  let remainder : signedModFor (GF := GF) (hG := hG) (fun _ => True) :=
    fun p q r x y h _ => mod p q r x y h
  let symbol : jacobiArgsFor (GF := GF) (hG := hG) (fun _ => True) none none :=
    fun p q x y h _ => jac p q x y h
  wp_modularRootFor (P := fun _ => True) (by simp)
    (wp_root3 (by simp) power cmp add sub rsh)
    (wp_root5 (by simp) power product remainder cmp add sub rsh lsh)
    (wp_tonelli (by simp) power product remainder symbol cmp add sub rsh trailing set set64 setBit)
    remainder symbol set64 compare dst src prime z x p primeP trivial

end Perennial.math.big
