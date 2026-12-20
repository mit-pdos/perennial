/- Signed division with simultaneous quotient and remainder updates. -/
module

public import Perennial.Proof.math.big.TruncatedDivision
public import Perennial.Proof.math.big.DivisionInputs

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev signedQuoRem : Prop :=
  ∀ (p q r t : Loc) (x y : Int), y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ divisionInputs p t q r x y }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"QuoRem"))
        (Val #q)) (Val #r)) (Val #t))
    {{ RET (PairV #p #t); ownInt p (x.tdiv y) ∗ ownInt t (x.tmod y) ∗ divisionKept p t q r x y }}

abbrev readyQuoRem : Prop :=
  ∀ (p q r t : Loc) (x y : Int) (R : IProp GF), y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ divisionReady p t q r x y R }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"QuoRem"))
        (Val #q)) (Val #r)) (Val #t))
    {{ RET (PairV #p #t); ownInt p (x.tdiv y) ∗ ownInt t (x.tmod y) ∗ R }}

abbrev signedQuoRemFor (P : Int → Prop) : Prop :=
  ∀ (p q r t : Loc) (x y : Int), y ≠ 0 → P y.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ divisionInputs p t q r x y }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"QuoRem"))
        (Val #q)) (Val #r)) (Val #t))
    {{ RET (PairV #p #t); ownInt p (x.tdiv y) ∗ ownInt t (x.tmod y) ∗ divisionKept p t q r x y }}

abbrev readyQuoRemFor (P : Int → Prop) : Prop :=
  ∀ (p q r t : Loc) (x y : Int) (R : IProp GF), y ≠ 0 → P y.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ divisionReady p t q r x y R }}
      (App (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"QuoRem"))
        (Val #q)) (Val #r)) (Val #t))
    {{ RET (PairV #p #t); ownInt p (x.tdiv y) ∗ ownInt t (x.tmod y) ∗ R }}

set_option maxHeartbeats 2000000 in
theorem wp_quoRem_readyFor {P : Int → Prop} (div : magnitudeDivFor (GF := GF) (hG := hG) P) :
    readyQuoRemFor (GF := GF) (hG := hG) P := fun p q r t x y R hne ok => by
  wp_start as H
  iunfold divisionReady at H
  icases H with
    ⟨%a, %e, %b, %c, %ws, %vs, %xs, %ys, %dx, %dy, Hp, Ht, Hq, Hr,
      Hw, Hwc, Hv, Hvc, Hx, Hy, Hkeep, ⟨%hx, %ax, %bx⟩, %hy, %ay, %cy⟩
  icases borrow_headers p t q r a e b c dx dy hx hy $$ [$Hp $Ht $Hq $Hr] with
    ⟨Hp, Ht, Hq, Hr, Hback⟩
  ihave %np := typedPointsto_not_null $$ Hp
  ihave %nt := typedPointsto_not_null $$ Ht
  ihave Hp := typedPointsto_split _ _ _ $$ Hp
  ihave Ht := typedPointsto_split _ _ _ $$ Ht
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hpn, Hpa, -⟩
  icases Ht with ⟨Htn, Hta, -⟩
  ihave %nq := typedPointsto_not_null $$ Hq
  ihave %nr := typedPointsto_not_null $$ Hr
  ihave Hq := typedPointsto_split _ _ _ $$ Hq
  ihave Hr := typedPointsto_split _ _ _ $$ Hr
  simp only [TypedPointsto.typedPointstoDef]
  icases Hq with ⟨Hqn, Hqa, -⟩
  icases Hr with ⟨Hrn, Hra, -⟩
  wp_auto
  wp_method_call
  wp_auto
  ihave Hp : (p ↦{DFrac.own (1 : Qp).half} a : IProp GF) $$ [Hpn Hpa]
  · iapply typedPointsto_combine _ _ _ np
    simp only [TypedPointsto.typedPointstoDef]; iframe
  ihave Ht : (t ↦{DFrac.own (1 : Qp).half} e : IProp GF) $$ [Htn Hta]
  · iapply typedPointsto_combine _ _ _ nt
    simp only [TypedPointsto.typedPointstoDef]; iframe
  ihave Hq : (q ↦{dx.getD (.own (1 : Qp).half.half)} b : IProp GF) $$ [Hqn Hqa]
  · iapply typedPointsto_combine _ _ _ nq
    simp only [TypedPointsto.typedPointstoDef]; iframe
  ihave Hr : (r ↦{dy.getD (.own (1 : Qp).half.half)} c : IProp GF) $$ [Hrn Hra]
  · iapply typedPointsto_combine _ _ _ nr
    simp only [TypedPointsto.typedPointstoDef]; iframe
  icases Hback $$ Hp Ht Hq Hr with ⟨Hp, Ht, Hq, Hr⟩
  have frame := division_frame (GF := GF) _ _ _ _ _ _ _ _ _ _ ax ay
  have call := div null (W64 0) _ _ _ _ _ _ _ _ bx.2.1 cy.2.1 (nonempty_divisor _ _ _ cy.1 hne) (by rw [← divisor_value _ _ _ cy.1]; exact ok) frame
  simp only [optionalStack, ↓reduceIte] at call
  wp_apply call $$ [$Hw $Hwc $Hv $Hvc $Hx $Hy] as %s %u
    ⟨%qs, %rs, -, ⟨Hx, Hy⟩, Hqs, Hqc, -, Hrs, Hrc, %hv⟩
  ihave %ls := ownSlice_len $$ Hqs
  ihave %lu := ownSlice_len $$ Hrs
  obtain ⟨vq, vr⟩ := truncated_values _ _ _ _ _ _ _ _ bx.1 cy.1 hv.2.2.1 hv.2.2.2
  obtain ⟨b', hb, nb, eqb⟩ := updated_header (GF := GF) _ _ _ _ _ _ _ hx s u
  obtain ⟨c', hc, nc, eqc⟩ := updated_header (GF := GF) _ _ _ _ _ _ _ hy s u
  have borrow := borrow_headers (GF := GF) _ _ _ _ _ _ _ _ _ _ hb hc
  rw [← eqb, ← eqc] at borrow
  icases borrow $$ [$Hp $Ht $Hq $Hr] with ⟨Hp, Ht, Hq, Hr, Hback⟩
  ihave %np := typedPointsto_not_null $$ Hp
  ihave %nt := typedPointsto_not_null $$ Ht
  ihave Hp := typedPointsto_split _ _ _ $$ Hp
  ihave Ht := typedPointsto_split _ _ _ $$ Ht
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hpn, Hpa, -⟩
  icases Ht with ⟨Htn, Hta, -⟩
  ihave %nq := typedPointsto_not_null $$ Hq
  ihave %nr := typedPointsto_not_null $$ Hr
  ihave Hq := typedPointsto_split _ _ _ $$ Hq
  ihave Hr := typedPointsto_split _ _ _ $$ Hr
  simp only [TypedPointsto.typedPointstoDef]
  icases Hq with ⟨Hqn, Hqa, -⟩
  icases Hr with ⟨Hrn, Hra, -⟩

  wp_if_destruct
  all_goals wp_if_destruct
  all_goals
    ihave Hp : (p ↦{DFrac.own (1 : Qp).half} {a with abs' := s} : IProp GF) $$ [Hpn Hpa]
    · iapply typedPointsto_combine _ _ _ np
      simp only [TypedPointsto.typedPointstoDef]; iframe
    ihave Ht : (t ↦{DFrac.own (1 : Qp).half} {e with abs' := u} : IProp GF) $$ [Htn Hta]
    · iapply typedPointsto_combine _ _ _ nt
      simp only [TypedPointsto.typedPointstoDef]; iframe
    ihave Hq : (q ↦{dx.getD (.own (1 : Qp).half.half)} b' : IProp GF) $$ [Hqn Hqa]
    · iapply typedPointsto_combine _ _ _ nq
      simp only [TypedPointsto.typedPointstoDef]; iframe
    ihave Hr : (r ↦{dy.getD (.own (1 : Qp).half.half)} c' : IProp GF) $$ [Hrn Hra]
    · iapply typedPointsto_combine _ _ _ nr
      simp only [TypedPointsto.typedPointstoDef]; iframe
    icases Hback $$ Hp Ht Hq Hr with ⟨Hp, Ht, Hq, Hr⟩
    ihave Hkeep := Hkeep $$ Hq Hr Hx Hy
    wp_auto
    iapply HΦ
    iframe Hkeep
    unfold ownInt
    isplitl [Hp Hqs Hqc]
    · iexists _, qs
      iframe
      ipureintro
      refine ⟨?_, hv.1, ?_⟩
      · first
        | simpa [nb, nc] using vq
        | have he : qs = [] := List.length_eq_zero_iff.mp (by word)
          simpa [he, natValue] using vq
      first
      | exact fun _ => rfl
      | intro h
        have : 0 < qs.length := by word
        simp [h] at this
    iexists _, rs
    iframe
    ipureintro
    refine ⟨?_, hv.2.1, ?_⟩
    · first
      | simpa [nb] using vr
      | have he : rs = [] := List.length_eq_zero_iff.mp (by word)
        simpa [he, natValue] using vr
    first
    | exact fun _ => rfl
    | intro h
      have : 0 < rs.length := by word
      simp [h] at this

theorem wp_quoRemFor {P : Int → Prop} (div : magnitudeDivFor (GF := GF) (hG := hG) P) :
    signedQuoRemFor (GF := GF) (hG := hG) P := fun p q r t x y hne ok => by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  ihave H := open_division p t q r x y $$ H
  wp_apply wp_quoRem_readyFor div p q r t x y _ hne ok $$ [$H] as H
  iapply HΦ
  iexact H

theorem wp_quoRem_ready (div : magnitudeDiv (GF := GF) (hG := hG)) :
    readyQuoRem (GF := GF) (hG := hG) := fun p q r t x y R hne =>
  wp_quoRem_readyFor (magnitudeDiv.unrestricted div) p q r t x y R hne trivial

theorem wp_quoRem (div : magnitudeDiv (GF := GF) (hG := hG)) :
    signedQuoRem (GF := GF) (hG := hG) := fun p q r t x y hne =>
  wp_quoRemFor (magnitudeDiv.unrestricted div) p q r t x y hne trivial

omit package_sem in
theorem signedQuoRem.unrestricted (qr : signedQuoRem (GF := GF) (hG := hG)) :
    signedQuoRemFor (GF := GF) (hG := hG) (fun _ => True) :=
  fun p q r t x y hne _ => qr p q r t x y hne

end Perennial.math.big
