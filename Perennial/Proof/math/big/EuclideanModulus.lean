/- The saved divisor in Int.Mod may be the original integer or a copy. -/
module

public import Perennial.Proof.math.big.SavedDivisor
public import Perennial.Spec.math.big.Int__Add
public import Perennial.Spec.math.big.Int__Sub
public import Perennial.Spec.math.big.Int__Set

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_euclideanModFor {P : Int → Prop}
    (qr : signedQuoRemFor (GF := GF) (hG := hG) P)
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_Add : math.big.Int.Add.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG))
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) (ok : P y.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mod")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x % y) ∗ keptInputs p q r x y }} := by
  wp_start as H
  ihave %he := binary_agree _ _ _ _ _ $$ H
  icases binary_divisor p q r x y $$ H with ⟨%z0, Hr, Hp, Hreturn⟩
  wp_auto
  wp_bind (If (If _ _ _) _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ p ∗ y_ptr ↦ r ∗
    ownInt r y ∗ receiverSlot p r z0 ∗ ∃ l : Loc, y0_ptr ↦ l ∗ savedDivisor p r l y))) $$ [z y y0 Hp Hr]
  · wp_if_destruct
    all_goals unfold receiverSlot
    rotate_left
    focus
      rw [ite_eq_right Hif]
      icases read_int p z0 $$ Hp with ⟨%a, Hp, Hbp, -⟩
      icases read_int r y $$ Hr with ⟨%c, Hr, Hbr, -⟩
      wp_auto
      wp_apply wp_alias a.abs' c.abs'
      ihave Hp := Hbp $$ Hp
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
      ihave %hl := ownInt_ne l r _ _ $$ [$Hl $Hr]
      wp_auto
      have copy := wp_Set l r 0 y
      rw [ite_eq_right hl, ite_eq_right hl] at copy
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
  ihave H := Hreturn $$ Hr Hp
  wp_auto
  ihave Ht := ownInt_zero q_ptr $$ q
  icases fresh_division p q_ptr q r x y $$ [$H $Ht] with ⟨H, -, %tq, %tr⟩
  ihave H := swap_division _ _ _ _ _ _ tq tr $$ H
  wp_apply qr q_ptr q r p x y hne ok $$ [$H] as ⟨-, Hp, Hkeep⟩
  ihave Hkeep := swap_kept _ _ _ _ _ _ $$ Hkeep
  ihave Hkeep := fresh_kept _ _ _ _ _ _ tq tr $$ Hkeep
  icases read_int p _ $$ Hp with ⟨%a, Hp, Hback, %ha⟩
  have adjust := euclidean_adjust x y hne
  wp_auto
  rw [ha]
  wp_if_destruct
  · ihave Hp := Hback $$ Hp
    icases kept_divisor p q r l x y he $$ [$Hsaved $Hkeep] with ⟨Hl, Hret⟩
    icases read_int l y $$ Hl with ⟨%b, Hl, Hbl, %hb⟩
    wp_auto
    rw [hb]
    ihave Hl := Hbl $$ Hl
    icases adjust_inputs p l _ _ $$ [$Hp $Hl] with ⟨H, Hout⟩
    wp_if_destruct
    · wp_apply wp_Sub p p l _ _ $$ [$H] as ⟨Hp, Hk⟩
      rw [((adjust.1 (by assumption)).1 (by assumption)).2]
      ihave Hl := Hout $$ Hk
      ihave Hkeep := Hret $$ Hl
      iapply HΦ
      iframe
    wp_apply wp_Add p p l _ _ $$ [$H] as ⟨Hp, Hk⟩
    rw [((adjust.1 (by assumption)).2 (by assumption)).2]
    ihave Hl := Hout $$ Hk
    ihave Hkeep := Hret $$ Hl
    iapply HΦ
    iframe
  ihave Hp := Hback $$ Hp
  rw [(adjust.2 (by assumption)).2]
  iapply HΦ
  iframe

theorem wp_euclideanMod
    (qr : signedQuoRem (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_Add : math.big.Int.Add.spec (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG))
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mod")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x % y) ∗ keptInputs p q r x y }} :=
  wp_euclideanModFor (signedQuoRem.unrestricted qr) wp_alias wp_Set wp_Add wp_Sub p q r x y hne trivial

end Perennial.math.big
