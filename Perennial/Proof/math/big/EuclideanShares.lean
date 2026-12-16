/- Fractional division. A fresh temporary may be either output of QuoRem.
The divisor needed for Euclidean correction is either a read share or a copy. -/
module

public import Perennial.Proof.math.big.SavedDivisor
public import Perennial.Proof.math.big.FractionalOps
public import Perennial.Proof.math.big.Arithmetic
public import Perennial.Spec.math.big.Int__QuoRem
public import Perennial.Spec.math.big.Int__DivMod
public import Perennial.Spec.math.big.Int__Div
public import Perennial.Spec.math.big.Int__Mod
public import Perennial.Spec.math.big.Int__Set
public import Perennial.Spec.math.big.Int__Add
public import Perennial.Spec.math.big.Int__Sub
public import Perennial.Spec.math.big.alias

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

private theorem fresh_ne (p t q : Loc) (z x : Int) (d : DFrac) :
    (ownInt t 0 ∗ ownInt p z ∗ (if p = q then iprop(⌜z = x⌝) else ownInt q x d) : IProp GF) ⊢
      ⌜q ≠ t⌝ := by
  iintro ⟨Ht, Hp, Hq⟩
  by_cases h : p = q
  · subst q
    iapply ownInt_ne $$ [$Hp $Ht]
  simp only [h, ↓reduceIte]
  ihave %ne := ownInt_ne_frac _ _ _ _ _ $$ [$Ht $Hq]
  ipureintro; exact Ne.symm ne

private theorem divisor_view (p r : Loc) (z y : Int) (e : DFrac) :
    (ownInt p z ∗ (if p = r then iprop(⌜z = y⌝) else ownInt r y e) : IProp GF) ⊢
    ∃ f : DFrac, ownInt r y f ∗ receiverSlot p r z ∗
      (ownInt r y f -∗ receiverSlot p r z -∗
        ownInt p z ∗ (if p = r then iprop(⌜z = y⌝) else ownInt r y e)) := by
  unfold receiverSlot
  by_cases h : p = r
  · subst r
    simp only [↓reduceIte]
    iintro ⟨Hp, %hz⟩
    subst y
    iexists DFrac.own 1; iframe Hp
    isplitr; · itrivial
    iintro Hp _; iframe; ipureintro; rfl
  simp only [h, ↓reduceIte]
  iintro ⟨Hp, Hr⟩
  iexists e; iframe Hp Hr
  iintro Hr Hp; iframe

private theorem recover_divisor (p r l : Loc) (y : Int) (e : DFrac) :
    (savedDivisor p r l y ∗ (if p = r then iprop(True) else ownInt r y e) : IProp GF) ⊢
    ∃ f : DFrac, ownInt l y f ∗ (ownInt l y f -∗ (if p = r then iprop(True) else ownInt r y e)) := by
  unfold savedDivisor
  split
  · rename_i h
    obtain ⟨hne, rfl⟩ := h
    simp only [hne, ↓reduceIte]
    iintro ⟨-, Hr⟩
    iexists e; iframe Hr; iintro H; iexact H
  iintro ⟨Hl, Hr⟩
  iexists DFrac.own 1; iframe Hl
  iintro _; iexact Hr

section calls
variable {name : GoString} {op : Int → Int → Int}
theorem wp_div_into (spec : fracDivision (GF := GF) name op)
    (p q r : Loc) (z x y : Int) (d : DFrac) (e : DFrac) (hy : y ≠ 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ ownInt q x d ∗ ownInt r y e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (op x y) ∗ ownInt q x d ∗ ownInt r y e }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hq, Hr⟩ HΦ
  ihave %pq := ownInt_ne_frac p q _ _ _ $$ [$Hp $Hq]
  ihave %pr := ownInt_ne_frac p r _ _ _ $$ [$Hp $Hr]
  specialize spec p q r z x y d e hy
  simp only [fracInputs, fracKept, pq, pr, ↓reduceIte] at spec
  wp_apply spec $$ [$Hp $Hq $Hr] as H
  iapply HΦ; iexact H

theorem wp_div_left (spec : fracDivision (GF := GF) name op)
    (p r : Loc) (x y : Int) (e : DFrac) (hy : y ≠ 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ ownInt r y e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! name)) (Val #p)) (Val #r))
    {{ RET #p; ownInt p (op x y) ∗ ownInt r y e }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hr⟩ HΦ
  ihave %pr := ownInt_ne_frac p r _ _ _ $$ [$Hp $Hr]
  specialize spec p p r x x y (.own 1) e hy
  simp [fracInputs, fracKept, pr] at spec
  wp_apply spec $$ [Hp Hr] as ⟨Hp, -, Hr⟩
  · iframe
  iapply HΦ; iframe

end calls

variable [package_sem : math.big.Assumptions]

theorem wp_pair_shares (div : magnitudeDiv (GF := GF) (hG := hG)) :
    Int.QuoRem.fracSpec (GF := GF) (hG := hG) := fun p q r t z w x y d e hne => by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  ihave H := open_pair p t q r z w x y d e $$ H
  wp_apply wp_quoRem_ready div p q r t x y _ hne $$ [$H] as H
  iapply HΦ; iexact H

theorem wp_euclideanDivShares
    (qr : Int.QuoRem.fracSpec (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : nat.sub.spec (GF := GF) (hG := hG)) :
    Int.Div.fracSpec (GF := GF) (hG := hG) := fun p q r z0 x y d e hne => by
  wp_start as H
  unfold fracInputs fracKept
  icases H with ⟨Hp, Hq, Hr⟩
  icases divisor_view p r z0 y e $$ [$Hp $Hr] with ⟨%f, Hr, Hp, Hreturn⟩
  icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  icases read_int r y f $$ Hr with ⟨%c, Hr, Hback, %hc⟩
  icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
  wp_auto
  ihave Hr := Hrc $$ Hrn Hra
  ihave Hr := Hback $$ Hr
  icases Hreturn $$ Hr Hp with ⟨Hp, Hr⟩
  ihave Ht := ownInt_zero r_ptr $$ r
  ihave %tq := fresh_ne p r_ptr q z0 x d $$ [$Ht $Hp $Hq]
  ihave %tr := fresh_ne p r_ptr r z0 y e $$ [$Ht $Hp $Hr]
  have call := qr p q r r_ptr z0 0 x y d e hne
  simp only [pairInputs, pairKept, divisionSource, tq, tr, eq_comm (a := q) (b := p), eq_comm (a := x) (b := z0),
    eq_comm (a := r) (b := p), eq_comm (a := y) (b := z0), ↓reduceIte, _root_.or_false] at call
  wp_apply call $$ [$Hp $Ht $Hq $Hr] as ⟨Hp, Ht, Hq, Hr⟩
  icases read_int r_ptr _ $$ Ht with ⟨%a, Ht, -, %ha⟩
  have adjust := euclidean_adjust x y hne
  wp_auto
  rw [ha, hc]
  wp_if_destruct
  · ihave H := arithmetic_one p one _ s $$ [$Hp $Hptr $Hw]
    wp_if_destruct
    · wp_apply wp_add_framed wp_cmp wp_add wp_sub p p one _ 1 iprop(True) $$ [$H] as ⟨Hp, -⟩
      rw [((adjust.1 (by assumption)).1 (by assumption)).1]
      iapply HΦ
      iframe
    wp_apply wp_sub_framed wp_cmp wp_add wp_sub p p one _ 1 iprop(True) $$ [$H] as ⟨Hp, -⟩
    rw [((adjust.1 (by assumption)).2 (by assumption)).1]
    iapply HΦ
    iframe
  rw [(adjust.2 (by assumption)).1]
  iapply HΦ
  iframe

theorem wp_euclideanModShares
    (qr : Int.QuoRem.fracSpec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_Set : ∀ d, math.big.Int.Set.fracSpec (GF := GF) (hG := hG) d)
    (wp_Add : math.big.Int.Add.fracSpec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.fracSpec (GF := GF) (hG := hG)) :
    Int.Mod.fracSpec (GF := GF) (hG := hG) := fun p q r z0 x y d e hne => by
  wp_start as H
  unfold fracInputs fracKept
  icases H with ⟨Hp, Hq, Hr⟩
  icases divisor_view p r z0 y e $$ [$Hp $Hr] with ⟨%f, Hr, Hp, Hreturn⟩
  wp_auto
  wp_bind (If (If _ _ _) _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ p ∗ y_ptr ↦ r ∗
    ownInt r y f ∗ receiverSlot p r z0 ∗ ∃ l : Loc, y0_ptr ↦ l ∗ savedDivisor p r l y))) $$ [z y y0 Hp Hr]
  · wp_if_destruct
    all_goals unfold receiverSlot
    rotate_left
    focus
      rw [ite_eq_right Hif]
      icases read_int p z0 $$ Hp with ⟨%a, Hp, Hbp, -⟩
      icases read_int r y f $$ Hr with ⟨%c, Hr, Hbr, -⟩
      icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
      wp_auto
      wp_apply wp_alias a.abs' c.abs'
      ihave Hp := Hbp $$ Hp
      ihave Hr := Hrc $$ Hrn Hra
      ihave Hr := Hbr $$ Hr
      wp_if_destruct
      rotate_left
      focus
        iframe z y Hr Hp
        iexists r
        unfold savedDivisor
        rw [ite_eq_left ⟨by assumption, rfl⟩]
        iframe
    all_goals
      wp_alloc l as Hl
      ihave Hl := ownInt_zero l $$ Hl
      ihave %hl := ownInt_ne_frac l r _ _ _ $$ [$Hl $Hr]
      wp_auto
      have copy := wp_Set f l r 0 y
      simp only [hl, ↓reduceIte] at copy
      wp_apply copy $$ [$Hr $Hl] as ⟨Hl, Hr⟩
      iframe z y Hr Hp
      isplitr
      · ipureintro; rfl
      iexists l
      unfold savedDivisor
      rw [ite_eq_right (fun h => hl h.2)]
      iframe
  iintro %ret ⟨%hex, z, y, Hr, Hp, %l, y0, Hsaved⟩
  subst ret
  icases Hreturn $$ Hr Hp with ⟨Hp, Hr⟩
  wp_auto
  ihave Ht := ownInt_zero q_ptr $$ q
  ihave %tq := fresh_ne p q_ptr q z0 x d $$ [$Ht $Hp $Hq]
  ihave %tr := fresh_ne p q_ptr r z0 y e $$ [$Ht $Hp $Hr]
  have call := qr q_ptr q r p 0 z0 x y d e hne
  simp only [pairInputs, pairKept, divisionSource, tq, tr, eq_comm (a := q) (b := p), eq_comm (a := x) (b := z0),
    eq_comm (a := r) (b := p), eq_comm (a := y) (b := z0), ↓reduceIte, _root_.false_or] at call
  wp_apply call $$ [$Ht $Hp $Hq $Hr] as ⟨-, Hp, Hq, Hr⟩
  icases read_int p _ $$ Hp with ⟨%a, Hp, Hback, %ha⟩
  have adjust := euclidean_adjust x y hne
  wp_auto
  rw [ha]
  wp_if_destruct
  · ihave Hp := Hback $$ Hp
    icases recover_divisor p r l y e $$ [$Hsaved $Hr] with ⟨%g, Hl, Hret⟩
    icases read_int l y g $$ Hl with ⟨%b, Hl, Hbl, %hb⟩
    icases readIntHeader _ _ _ $$ Hl with ⟨Hln, Hla, Hlc⟩
    wp_auto
    rw [hb]
    ihave Hl := Hlc $$ Hln Hla
    ihave Hl := Hbl $$ Hl
    wp_if_destruct
    · wp_apply wp_left wp_Sub p l _ y g $$ [$Hp $Hl] as ⟨Hp, Hl⟩
      rw [((adjust.1 (by assumption)).1 (by assumption)).2]
      ihave Hr := Hret $$ Hl
      iapply HΦ
      iframe
    wp_apply wp_left wp_Add p l _ y g $$ [$Hp $Hl] as ⟨Hp, Hl⟩
    rw [((adjust.1 (by assumption)).2 (by assumption)).2]
    ihave Hr := Hret $$ Hl
    iapply HΦ
    iframe
  ihave Hp := Hback $$ Hp
  rw [(adjust.2 (by assumption)).2]
  iapply HΦ
  iframe

theorem wp_euclideanPairShares
    (qr : Int.QuoRem.fracSpec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_Set : ∀ d, math.big.Int.Set.fracSpec (GF := GF) (hG := hG) d)
    (wp_Add : math.big.Int.Add.fracSpec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.fracSpec (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : nat.sub.spec (GF := GF) (hG := hG)) :
    Int.DivMod.fracSpec (GF := GF) (hG := hG) := fun p q r t ht z0 w x y d e hne => by
  wp_start as H
  simp only [pairInputs, pairKept, divisionSource, Ne.symm ht, eq_comm (a := r) (b := p), eq_comm (a := y) (b := z0),
    ↓reduceIte, _root_.or_false]
  icases H with ⟨Hp, Ht, Hq, Hr⟩
  icases divisor_view p r z0 y e $$ [$Hp $Hr] with ⟨%f, Hr, Hp, Hreturn⟩
  wp_auto
  wp_bind (If (If _ _ _) _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ p ∗ y_ptr ↦ r ∗
    ownInt r y f ∗ receiverSlot p r z0 ∗ ∃ l : Loc, y0_ptr ↦ l ∗ savedDivisor p r l y))) $$ [z y y0 Hp Hr]
  · wp_if_destruct
    all_goals unfold receiverSlot
    rotate_left
    focus
      rw [ite_eq_right Hif]
      icases read_int p z0 $$ Hp with ⟨%a, Hp, Hbp, -⟩
      icases read_int r y f $$ Hr with ⟨%c, Hr, Hbr, -⟩
      icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
      wp_auto
      wp_apply wp_alias a.abs' c.abs'
      ihave Hp := Hbp $$ Hp
      ihave Hr := Hrc $$ Hrn Hra
      ihave Hr := Hbr $$ Hr
      wp_if_destruct
      rotate_left
      focus
        iframe z y Hr Hp
        iexists r
        unfold savedDivisor
        rw [ite_eq_left ⟨by assumption, rfl⟩]
        iframe
    all_goals
      wp_alloc l as Hl
      ihave Hl := ownInt_zero l $$ Hl
      ihave %hl := ownInt_ne_frac l r _ _ _ $$ [$Hl $Hr]
      wp_auto
      have copy := wp_Set f l r 0 y
      simp only [hl, ↓reduceIte] at copy
      wp_apply copy $$ [$Hr $Hl] as ⟨Hl, Hr⟩
      iframe z y Hr Hp
      isplitr
      · ipureintro; rfl
      iexists l
      unfold savedDivisor
      rw [ite_eq_right (fun h => hl h.2)]
      iframe
  iintro %ret ⟨%hex, z, y, Hr, Hp, %l, y0, Hsaved⟩
  subst ret
  icases Hreturn $$ Hr Hp with ⟨Hp, Hr⟩
  wp_auto
  have call := qr p q r t z0 w x y d e hne
  simp only [pairInputs, pairKept, divisionSource, Ne.symm ht, eq_comm (a := r) (b := p), eq_comm (a := y) (b := z0),
    ↓reduceIte, _root_.or_false] at call
  wp_apply call $$ [$Hp $Ht $Hq $Hr] as ⟨Hp, Ht, Hq, Hr⟩
  icases read_int t _ $$ Ht with ⟨%a, Ht, Hback, %ha⟩
  have adjust := euclidean_adjust x y hne
  wp_auto
  rw [ha]
  wp_if_destruct
  · ihave Ht := Hback $$ Ht
    icases recover_divisor p r l y e $$ [$Hsaved $Hr] with ⟨%g, Hl, Hret⟩
    icases read_int l y g $$ Hl with ⟨%b, Hl, Hbl, %hb⟩
    icases readIntHeader _ _ _ $$ Hl with ⟨Hln, Hla, Hlc⟩
    wp_auto
    rw [hb]
    ihave Hl := Hlc $$ Hln Hla
    ihave Hl := Hbl $$ Hl
    icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
    ihave Hinc := arithmetic_one p one _ s $$ [$Hp $Hptr $Hw]
    wp_if_destruct
    · wp_apply wp_add_framed wp_cmp wp_add wp_sub p p one _ 1 iprop(True) $$ [$Hinc] as ⟨Hp, -⟩
      wp_apply wp_left wp_Sub t l _ y g $$ [$Ht $Hl] as ⟨Ht, Hl⟩
      obtain ⟨eq, em⟩ := (adjust.1 (by assumption)).1 (by assumption)
      rw [eq, em]
      ihave Hr := Hret $$ Hl
      iapply HΦ
      iframe
    wp_apply wp_sub_framed wp_cmp wp_add wp_sub p p one _ 1 iprop(True) $$ [$Hinc] as ⟨Hp, -⟩
    wp_apply wp_left wp_Add t l _ y g $$ [$Ht $Hl] as ⟨Ht, Hl⟩
    obtain ⟨eq, em⟩ := (adjust.1 (by assumption)).2 (by assumption)
    rw [eq, em]
    ihave Hr := Hret $$ Hl
    iapply HΦ
    iframe
  ihave Ht := Hback $$ Ht
  obtain ⟨eq, em⟩ := adjust.2 (by assumption)
  rw [eq, em]
  iapply HΦ
  iframe

end Perennial.math.big
