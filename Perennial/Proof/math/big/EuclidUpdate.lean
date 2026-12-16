/- A single multiprecision Euclidean step, with optional coefficient updates. -/
module

public import Perennial.Proof.math.big.QuotientRemainder
public import Perennial.Proof.math.big.IntegerProduct
public import Perennial.Proof.math.big.SavedDivisor
public import Perennial.Spec.math.big.Int__Sub
public import Perennial.Spec.math.big.Int__Mul

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem scratch_division (p t q r : Loc) (x y u v : Int) :
    (signedInt p u ∗ signedInt t v ∗ ownInt q x ∗ ownInt r y : IProp GF) ⊢
    divisionReady p t q r x y iprop(ownInt q x ∗ ownInt r y) := by
  unfold signedInt divisionReady ownInt
  iintro ⟨⟨%a, %ws, Hp, Hw, Hwc, -⟩, ⟨%e, %vs, Ht, Hv, Hvc, -⟩,
    ⟨%b, %xs, Hq, Hx, Hxc, %hx⟩, %c, %ys, Hr, Hy, Hyc, %hy⟩
  iexists a, e, b, c, ws, vs, xs, ys, some (DFrac.own 1), some (DFrac.own 1)
  simp only [sourceHeader, operand]
  iframe Hp Ht Hq Hr Hw Hwc Hv Hvc Hx Hy
  isplitl
  · iintro Hq Hr Hx Hy
    isplitl [Hq Hx Hxc]
    · iexists b, xs
      iframe
      ipureintro; exact hx
    iexists c, ys
    iframe
    ipureintro; exact hy
  isplitr
  · ipureintro; exact ⟨by simp [headerAlias], by simp [divisionAlias], hx⟩
  ipureintro; exact ⟨by simp [headerAlias], by simp [divisionAlias], hy⟩

def coefficients (extended : Bool) (p t : Loc) (u v : Int) : IProp GF :=
  if extended then iprop(ownInt p u ∗ ownInt t v) else iprop(True)

variable [package_sem : math.big.Assumptions]

abbrev rightProduct (P : Int → Prop) : Prop :=
  ∀ (p q r : Loc) (x y : Int), q ≠ r → P y.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mul")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x * y) ∗ keptInputs p q r x y }}

theorem rightProduct.unrestricted (mul : signedMul (GF := GF) (hG := hG)) :
    rightProduct (GF := GF) (hG := hG) (fun _ => True) :=
  fun p q r x y _ _ => wp_publicMul mul p q r x y

abbrev euclideanStepFor (P : Int → Prop) : Prop :=
  ∀ (a b ua ub q r : Loc) (extended : Bool) (x y u v s t : Int), y ≠ 0 →
    P y.natAbs → P v.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt a x ∗ ownInt b y ∗
        coefficients extended ua ub u v ∗ signedInt q s ∗ signedInt r t }}
      (App (App (App (App (App (App (App (Val (@! euclidUpdate)) (Val #a)) (Val #b))
        (Val #ua)) (Val #ub)) (Val #q)) (Val #r)) (Val #extended))
    {{ (p l : Loc), RET (PairV (PairV (PairV (PairV #b #r) #a) #p) #l);
        ownInt b y ∗ ownInt r (x.tmod y) ∗ coefficients extended p l v (u - x.tdiv y * v) ∗
        ∃ val : Int, signedInt q val ∗ signedInt a x }}

abbrev euclideanStep : Prop := euclideanStepFor (GF := GF) (hG := hG) (fun _ => True)

theorem wp_euclidUpdateFor {P : Int → Prop}
    (qr : readyQuoRemFor (GF := GF) (hG := hG) P)
    (mul : rightProduct (GF := GF) (hG := hG) P)
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG)) :
    euclideanStepFor (GF := GF) (hG := hG) P := fun a b ua ub q r extended x y u v s t hy smallY smallV => by
  wp_start as ⟨Ha, Hb, Hu, Hq, Hr⟩
  ihave H := scratch_division q r a b x y s t $$ [$Hq $Hr $Ha $Hb]
  wp_auto
  wp_apply qr q a b r x y _ hy smallY $$ [$H] as ⟨Hq, Hr, Ha, Hb⟩
  ihave Ha := signed_of_own _ _ $$ Ha
  cases extended
  · wp_auto
    ihave Hq := signed_of_own _ _ $$ Hq
    iapply HΦ
    simp only [coefficients, Bool.false_eq_true, ↓reduceIte]
    iframe Hb Hr
    isplitr
    · ipureintro; trivial
    iexists x.tdiv y
    iframe
  simp only [coefficients, ↓reduceIte]
  icases Hu with ⟨Hu, Hv⟩
  wp_auto
  ihave %ne := ownInt_ne _ _ _ _ $$ [$Hq $Hv]
  icases adjust_inputs q ub _ _ $$ [$Hq $Hv] with ⟨H, Hret⟩
  wp_apply mul q q ub _ v ne smallV $$ [$H] as ⟨Hq, Hk⟩
  ihave Hv := Hret $$ Hk
  icases adjust_inputs ua q _ _ $$ [$Hu $Hq] with ⟨H, Hret⟩
  wp_apply wp_Sub ua ua q _ _ $$ [$H] as ⟨Hu, Hk⟩
  ihave Hq := Hret $$ Hk
  ihave Hq := signed_of_own _ _ $$ Hq
  iapply HΦ
  iframe Hb Hr Hv Hu
  iexists x.tdiv y * v
  iframe

theorem wp_euclideanStep
    (qr : readyQuoRem (GF := GF) (hG := hG))
    (mul : signedMul (GF := GF) (hG := hG))
    (wp_Sub : math.big.Int.Sub.spec (GF := GF) (hG := hG)) :
    euclideanStep (GF := GF) (hG := hG) :=
  wp_euclidUpdateFor (P := fun _ => True) (fun p q r t x y R ne _ => qr p q r t x y R ne)
    (rightProduct.unrestricted mul) wp_Sub

end Perennial.math.big
