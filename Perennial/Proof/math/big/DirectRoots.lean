/- The two direct modular square-root algorithms. -/
module

public import Perennial.Proof.math.big.RootFormulas
public import Perennial.Proof.math.big.IntegerPower
public import Perennial.Proof.math.big.IntegerProduct
public import Perennial.Proof.math.big.JacobiAlgorithm
public import Perennial.Spec.math.big.Int__Lsh
public import Perennial.Spec.math.big.Int__Exp
public import Perennial.Spec.math.big.Int__Mul

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem arithmetic_copy_one (p q r : Loc) (x z : Int) (s : GoSlice) :
    (ownInt p z ∗ ownInt q x ∗ r ↦□ Int'.mk false s ∗ s ↦*□ [W64 1] : IProp GF) ⊢
      arithmeticInputs p q r x 1 (ownInt q x) := by
  unfold arithmeticInputs ownInt
  iintro ⟨⟨%a,%ws,Hp,Hw,Hwc,-⟩,⟨%b,%xs,Hq,Hx,Hxc,%hx⟩,Hr,Hs⟩
  iexists a,b,Int'.mk false s,ws,xs,[W64 1],some (DFrac.own 1),some DFrac.discard,DFrac.own 1,DFrac.discard
  simp only [operand]
  iframe Hq Hr Hw Hwc Hx Hs
  isplitl
  · iintro Hq _; iframe Hp
    iintro Hx _; iexists b,xs; iframe; ipureintro; exact hx
  ipureintro
  exact ⟨by simp [sameInput], by simp [sameInput], hx.2.1, by simp [natNormalized], hx.1, rfl⟩

variable [package_sem : math.big.Assumptions]

theorem wp_powerMod (exp : signedPower (GF := GF) (hG := hG))
    (p q l m : Loc) (z x y n : Int) (hy : 0 ≤ y) (hn : 0 < n) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ ownInt m n }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Exp"))
        (Val #q)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (x^y.toNat%n) ∗ ownInt q x ∗ exponentSlot p l z y ∗ ownInt m n }} := by
  iintro %Φ ⟨#Hpkg,Hp,Hq,Hl,Hm⟩ HΦ
  ihave %ne : ⌜m ≠ null⌝ $$ [Hm]
  · unfold ownInt; icases Hm with ⟨%a,%ws,Hm,-⟩
    iapply typedPointsto_not_null $$ Hm
  have call := wp_Exp exp p q l m z x y n
  simp only [powerOutput,powerModulus,powerResult,ne,show ¬y < 0 by omega,false_and,
    ↓reduceIte,show (n.natAbs : Int) = n by omega] at call
  wp_apply call $$ [$Hp $Hq $Hl $Hm] as %ret ⟨Hq,Hl,Hm,%hr,%r,Hp,%he⟩
  subst ret r
  iapply HΦ; iframe

abbrev rootProduct (P : Int → Prop) : Prop :=
  ∀ (p q r : Loc) (x y : Int), (q = r → x = y) → P y.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mul")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x * y) ∗ keptInputs p q r x y }}

abbrev rootPower (P : Int → Prop) : Prop :=
  ∀ (p q l m : Loc) (z x y n : Int), 0 ≤ y → 0 < n → n%2 = 1 → P x.natAbs → P n →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗
      exponentSlot p l z y ∗ ownInt m n }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Exp"))
        (Val #q)) (Val #l)) (Val #m))
    {{ RET #p; ownInt p (x^y.toNat%n) ∗ ownInt q x ∗ exponentSlot p l z y ∗ ownInt m n }}

omit package_sem in
theorem rootPower.of_exp (exp : math.big.Int.Exp.spec (GF := GF) (hG := hG)) :
    rootPower (GF := GF) (hG := hG) (fun _ => True) := by
  intro p q l m z x y n hy hn _ _ _
  iintro %Φ ⟨#Hpkg,Hp,Hq,Hl,Hm⟩ HΦ
  ihave %ne : ⌜m ≠ null⌝ $$ [Hm]
  · unfold ownInt; icases Hm with ⟨%a,%ws,Hm,-⟩
    iapply typedPointsto_not_null $$ Hm
  have call := exp p q l m z x y n
  simp only [powerOutput,powerModulus,powerResult,ne,show ¬y < 0 by omega,false_and,
    ↓reduceIte,show (n.natAbs : Int) = n by omega] at call
  wp_apply call $$ [$Hp $Hq $Hl $Hm] as %ret ⟨Hq,Hl,Hm,%hr,%r,Hp,%he⟩
  subst ret r
  iapply HΦ; iframe

abbrev root3For (P : Int → Prop) : Prop :=
  ∀ (p q m : Loc) (z x n : Int), 0 < n → n % 2 = 1 → 0 ≤ x ∧ x < n → P (2*n) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗ ownInt m n }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"modSqrt3Mod4Prime")) (Val #q)) (Val #m))
    {{ RET #p; ownInt p (root3 x n) ∗ ownInt q x ∗ ownInt m n }}

theorem wp_root3 {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (exp : rootPower (GF := GF) (hG := hG) P)
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (p q m : Loc) (z x n : Int) (hn : 0 < n) (odd : n % 2 = 1)
    (hx : 0 ≤ x ∧ x < n) (size : P (2*n)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗ ownInt m n }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"modSqrt3Mod4Prime")) (Val #q)) (Val #m))
    {{ RET #p; ownInt p (root3 x n) ∗ ownInt q x ∗ ownInt m n }} := by
  wp_start as ⟨Hp,Hq,Hm⟩
  icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  wp_auto
  wp_alloc e as He
  wp_auto
  ihave He := ownInt_zero e $$ He
  ihave H := arithmetic_copy_one e m one n 0 s $$ [$He $Hm $Hptr $Hw]
  wp_apply wp_add_framed cmp add sub e m one n 1 (ownInt m n) $$ [$H] as ⟨He,Hm⟩
  have shift := rsh e e 0 (n+1) (W64 2)
  simp only [↓reduceIte] at shift
  wp_apply shift $$ [$He] as ⟨He,-⟩
  rw [Int.shiftRight_eq_div_pow]
  ihave %pe := ownInt_ne p e _ _ $$ [$Hp $He]
  have call := exp p q e m z x ((n+1)/4) n (by omega) hn odd
    (down _ _ (by omega) size) (down _ _ (by omega) size)
  simp only [exponentSlot,pe,↓reduceIte] at call
  wp_apply call $$ [$Hp $Hq $He $Hm]
    as ⟨Hp,Hq,-,Hm⟩
  iapply HΦ; unfold root3; iframe

abbrev root5For (P : Int → Prop) : Prop :=
  ∀ (p q m : Loc) (z x n : Int), 0 < n → n % 2 = 1 → 0 ≤ x ∧ x < n → P (2*n) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗ ownInt m n }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"modSqrt5Mod8Prime")) (Val #q)) (Val #m))
    {{ RET #p; ownInt p (root5 x n) ∗ ownInt q x ∗ ownInt m n }}

theorem wp_root5 {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (exp : rootPower (GF := GF) (hG := hG) P)
    (mul : rootProduct (GF := GF) (hG := hG) P)
    (mod : signedModFor (GF := GF) (hG := hG) P)
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (lsh : math.big.Int.Lsh.spec (GF := GF) (hG := hG))
    (p q m : Loc) (z x n : Int) (hn : 0 < n) (odd : n % 2 = 1)
    (hx : 0 ≤ x ∧ x < n) (size : P (2*n)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x ∗ ownInt m n }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"modSqrt5Mod8Prime")) (Val #q)) (Val #m))
    {{ RET #p; ownInt p (root5 x n) ∗ ownInt q x ∗ ownInt m n }} := by
  wp_start as ⟨Hp,Hq,Hm⟩
  icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  wp_auto
  wp_alloc e as He
  wp_auto
  ihave He := ownInt_zero e $$ He
  ihave %em := ownInt_ne e m _ _ $$ [$He $Hm]
  have shift := rsh e m 0 n (W64 3)
  simp only [em,↓reduceIte] at shift
  wp_apply shift $$ [$Hm $He] as ⟨He,Hm⟩
  rw [Int.shiftRight_eq_div_pow]
  wp_alloc t as Ht
  wp_auto
  ihave Ht := ownInt_zero t $$ Ht
  ihave %tq := ownInt_ne t q _ _ $$ [$Ht $Hq]
  have twice := lsh t q 0 x (W64 1)
  simp only [tq,↓reduceIte] at twice
  wp_apply twice $$ [$Hq $Ht] as ⟨Ht,Hq⟩
  rw [Int.shiftLeft_eq]
  norm_cast
  wp_alloc alpha as Ha
  wp_auto
  ihave Ha := ownInt_zero alpha $$ Ha
  ihave %ae := ownInt_ne alpha e _ _ $$ [$Ha $He]
  have call := exp alpha t e m 0 (x*2) (n/8) n (by omega) hn odd
    (down _ _ (by omega) size) (down _ _ (by omega) size)
  simp only [exponentSlot,ae,↓reduceIte] at call
  wp_apply call $$ [$Ha $Ht $He $Hm]
    as ⟨Ha,Ht,-,Hm⟩
  wp_alloc beta as Hb
  wp_auto
  ihave Hb := ownInt_zero beta $$ Hb
  let a := (x*2)^(n/8).toNat % n
  ihave %ba := ownInt_ne beta alpha _ _ $$ [$Hb $Ha]
  have small (u : Int) : P ((u%n).natAbs : Int) := by
    have := Int.emod_nonneg u (by omega : n ≠ 0)
    have := Int.emod_lt_of_pos u hn
    exact down _ _ (by omega) size
  have square := mul beta alpha alpha a a (fun _ => rfl) (small _)
  simp only [binaryInputs,keptInputs,ba,or_self,or_true,↓reduceIte] at square
  wp_apply square $$ [Ha Hb] as ⟨Hb,Ha,-⟩
  · iframe Ha; isplitr; · ipureintro; trivial
    iexists (0 : Int); iframe



  ihave %bm := ownInt_ne beta m _ _ $$ [$Hb $Hm]
  ihave %bt := ownInt_ne beta t _ _ $$ [$Hb $Ht]
  ihave %bq := ownInt_ne beta q _ _ $$ [$Hb $Hq]
  have reduce := fun u => mod beta beta m u n (by omega) (down _ _ (by omega) size)
  have twiceMul := mul beta beta t (a*a%n) (x*2) (fun h => (bt h).elim)
    (down _ _ (by omega) size)
  let b := (a*a%n*(x*2))%n
  have mulX := mul beta beta q (b-1) x (fun h => (bq h).elim) (down _ _ (by omega) size)
  have mulA := mul beta beta alpha ((b-1)*x%n) a (fun h => (ba h).elim) (small _)
  simp only [binaryInputs,keptInputs,bm,bt,bq,ba,true_or,or_self,↓reduceIte] at reduce twiceMul mulX mulA
  wp_apply reduce (a*a) $$ [$Hb $Hm] as ⟨Hb,-,Hm⟩
  wp_apply twiceMul $$ [$Hb $Ht] as ⟨Hb,-,-⟩
  wp_apply reduce _ $$ [$Hb $Hm] as ⟨Hb,-,Hm⟩
  ihave H := arithmetic_one beta one b s $$ [$Hb $Hptr $Hw]
  wp_apply wp_sub_framed cmp add sub beta beta one b 1 iprop(True) $$ [$H] as ⟨Hb,-⟩
  wp_apply mulX $$ [$Hb $Hq] as ⟨Hb,-,Hq⟩
  wp_apply reduce _ $$ [$Hb $Hm] as ⟨Hb,-,Hm⟩
  wp_apply mulA $$ [$Hb $Ha] as ⟨Hb,-,-⟩
  ihave %pb := ownInt_ne p beta _ _ $$ [$Hp $Hb]
  ihave %pm := ownInt_ne p m _ _ $$ [$Hp $Hm]
  have last := mod p beta m (((b-1)*x%n)*a) n (by omega) (down _ _ (by omega) size)
  simp only [binaryInputs,keptInputs,pb,pm,bm,or_self,↓reduceIte] at last
  wp_apply last $$ [Hp Hb Hm] as ⟨Hp,-,Hm⟩
  · iframe Hb Hm; iexists z; iframe
  iapply HΦ; unfold root5; unfold b a; iframe

end Perennial.math.big
