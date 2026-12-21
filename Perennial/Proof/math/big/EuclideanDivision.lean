/- Signed Euclidean quotient. -/
module

public import Perennial.Proof.math.big.Euclidean
public import Perennial.Proof.math.big.Arithmetic

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem wp_euclideanDivFor {P : Int → Prop}
    (qr : signedQuoRemFor (GF := GF) (hG := hG) P)
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : nat.sub.spec (GF := GF) (hG := hG))
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) (ok : P y.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Div")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x / y) ∗ keptInputs p q r x y }} := by
  wp_start as H
  icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  icases read_divisor p q r x y $$ H with ⟨%c, Hr, Hback, %hc⟩
  wp_auto
  ihave H := Hback $$ Hr
  ihave Ht := ownInt_zero r_ptr $$ r
  icases fresh_division p r_ptr q r x y $$ [$H $Ht] with ⟨H, -, %tq, %tr⟩
  wp_apply qr p q r r_ptr x y hne ok $$ [$H] as ⟨Hp, Ht, Hkeep⟩
  ihave Hkeep := fresh_kept _ _ _ _ _ _ tq tr $$ Hkeep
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

theorem wp_euclideanDiv
    (qr : signedQuoRem (GF := GF) (hG := hG))
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : nat.sub.spec (GF := GF) (hG := hG))
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Div")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x / y) ∗ keptInputs p q r x y }} :=
  wp_euclideanDivFor (signedQuoRem.unrestricted qr) wp_cmp wp_add wp_sub p q r x y hne trivial

end Perennial.math.big
