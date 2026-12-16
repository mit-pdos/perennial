/- Go truncates signed quotients toward zero. -/
module

public import Perennial.Proof.math.big.DivisionShares
public import Perennial.Proof.math.big.ReadSign

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem truncated_values (b c : Bool) (xs ys qs rs : List w64) (x y : Int)
    (hx : x = if b then -natValue xs else natValue xs)
    (hy : y = if c then -natValue ys else natValue ys)
    (he : natValue xs = natValue qs * natValue ys + natValue rs)
    (hr : natValue rs < natValue ys) :
    x.tdiv y = (if b != c then -natValue qs else natValue qs) ∧
    x.tmod y = (if b then -natValue rs else natValue rs) := by
  have nn := natValue_nonneg rs
  have hq : (natValue xs).tdiv (natValue ys) = natValue qs := by
    rw [Int.tdiv_eq_ediv_of_nonneg (natValue_nonneg _), he, Int.add_comm,
      Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt nn hr, Int.zero_add]
  have hm : (natValue xs).tmod (natValue ys) = natValue rs := by
    rw [Int.tmod_eq_emod_of_nonneg (natValue_nonneg _), he, Int.add_comm,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt nn hr]
  cases b <;> cases c <;>
    simp [hx, hy, Int.neg_tdiv, Int.tdiv_neg, Int.neg_tmod, Int.tmod_neg, hq, hm]

theorem nonempty_divisor (c : Bool) (ys : List w64) (y : Int)
    (hy : y = if c then -natValue ys else natValue ys) (hne : y ≠ 0) : ys ≠ [] := by
  intro h
  simp [h, natValue] at hy
  exact hne hy

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

omit package_sem in
theorem magnitudeDiv.unrestricted (div : magnitudeDiv (GF := GF) (hG := hG)) :
    magnitudeDivFor (GF := GF) (hG := hG) (fun _ => True) :=
  fun p n F R z t x y xs ys nx ny ne _ => div p n F R z t x y xs ys nx ny ne

omit package_sem [GooseExts] [GooseSemantics] [GooseInterp] go_gctx in
theorem divisor_value (c : Bool) (ys : List w64) (y : Int)
    (hy : y = if c then -natValue ys else natValue ys) : (y.natAbs : Int) = natValue ys := by
  have := natValue_nonneg ys
  rw [hy]; split <;> omega

theorem wp_quotientSharesFor {P : Int → Prop} (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (p q r : Loc) (z x y : Int) (d e : DFrac) (hne : y ≠ 0) (ok : P y.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ fracInputs p q r z x y d e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Quo")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x.tdiv y) ∗ fracKept p q r x y d e }} := by
  wp_start as H
  unfold fracInputs fracKept
  icases H with ⟨Hp, Hq, Hr⟩
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, %hz⟩
  icases single_view p q a ws z x d hz $$ Hq with
    ⟨%b, %xs, %dx, ⟨%aq, %ax, %bx⟩, Hq, Hx, Hkx⟩
  icases single_view p r a ws z y e hz $$ Hr with
    ⟨%c, %ys, %dy, ⟨%ar, %ay, %cy⟩, Hr, Hy, Hky⟩
  icases borrow_single_headers _ _ _ _ _ _ _ _ aq ar $$ [$Hp $Hq $Hr] with ⟨Hp, Hq, Hr, Hback⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
  icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
  wp_auto
  ihave Hp := Hpc $$ Hpn Hpa
  ihave Hq := Hqc $$ Hqn Hqa
  ihave Hr := Hrc $$ Hrn Hra
  icases Hback $$ Hp Hq Hr with ⟨Hp, Hq, Hr⟩
  wp_method_call
  wp_auto
  have frame := division_frame (GF := GF) a.abs' slice.nil b.abs' c.abs' ws [] xs ys dx dy
    (fun h => .inl (ax h)) (fun h => .inl (ay h))
  have call := div null (W64 0) _ _ _ _ _ _ _ _ bx.2.1 cy.2.1 (nonempty_divisor _ _ _ cy.1 hne) (by rw [← divisor_value _ _ _ cy.1]; exact ok) frame
  simp only [optionalStack, ↓reduceIte] at call
  wp_apply call $$ [Hws Hwc Hx Hy] as %s %t ⟨%qs, %rs, -, ⟨Hx, Hy⟩, Hqs, Hqc, -, -, -, %hv⟩
  · iframe Hws Hwc Hx Hy
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  ihave %ls := ownSlice_len $$ Hqs
  have hq := (truncated_values _ _ _ _ _ _ _ _ bx.1 cy.1 hv.2.2.1 hv.2.2.2).1
  wp_if_destruct
  · obtain ⟨b', hb, nb, eqb⟩ := updated_header (GF := GF) _ _ _ _ _ _ _ aq s s
    obtain ⟨c', hc, nc, eqc⟩ := updated_header (GF := GF) _ _ _ _ _ _ _ ar s s
    have borrow := borrow_single_headers (GF := GF) _ _ _ _ _ _ _ _ hb hc
    rw [← eqb, ← eqc] at borrow
    icases borrow $$ [$Hp $Hq $Hr] with ⟨Hp, Hq, Hr, Hback⟩
    icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
    icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
    wp_auto
    ihave Hq := Hqc $$ Hqn Hqa
    ihave Hr := Hrc $$ Hrn Hra
    icases Hback $$ Hp Hq Hr with ⟨Hp, Hq, Hr⟩
    wp_auto
    iapply HΦ
    ihave Hq := Hkx $$ Hq Hx
    ihave Hr := Hky $$ Hr Hy
    iframe Hq Hr
    unfold ownInt
    iexists _, qs
    iframe
    ipureintro
    refine ⟨?_, hv.1, ?_⟩
    · simpa [nb, nc] using hq
    intro h
    have : 0 < qs.length := by word
    simp [h] at this
  iapply HΦ
  ihave Hq := Hkx $$ Hq Hx
  ihave Hr := Hky $$ Hr Hy
  iframe Hq Hr
  unfold ownInt
  iexists _, qs
  iframe
  ipureintro
  have he : qs = [] := List.length_eq_zero_iff.mp (by word)
  exact ⟨by simpa [he, natValue] using hq, hv.1, fun _ => rfl⟩

theorem wp_quotientFor {P : Int → Prop} (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) (ok : P y.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Quo")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x.tdiv y) ∗ keptInputs p q r x y }} := by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  icases share_binary p q r x y $$ H with ⟨%z, %d, %e, H, Hback⟩
  wp_apply wp_quotientSharesFor div p q r z x y d e hne ok $$ [$H] as ⟨Hp, Hk⟩
  iapply HΦ; iframe Hp; iapply Hback $$ Hk

theorem wp_quotient (div : magnitudeDiv (GF := GF) (hG := hG))
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Quo")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x.tdiv y) ∗ keptInputs p q r x y }} :=
  wp_quotientFor (magnitudeDiv.unrestricted div) p q r x y hne trivial

theorem wp_remainderSharesFor {P : Int → Prop} (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (p q r : Loc) (z x y : Int) (d e : DFrac) (hne : y ≠ 0) (ok : P y.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ fracInputs p q r z x y d e }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Rem")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x.tmod y) ∗ fracKept p q r x y d e }} := by
  wp_start as H
  unfold fracInputs fracKept
  icases H with ⟨Hp, Hq, Hr⟩
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, %hz⟩
  icases single_view p q a ws z x d hz $$ Hq with
    ⟨%b, %xs, %dx, ⟨%aq, %ax, %bx⟩, Hq, Hx, Hkx⟩
  icases single_view p r a ws z y e hz $$ Hr with
    ⟨%c, %ys, %dy, ⟨%ar, %ay, %cy⟩, Hr, Hy, Hky⟩
  icases borrow_single_headers _ _ _ _ _ _ _ _ aq ar $$ [$Hp $Hq $Hr] with ⟨Hp, Hq, Hr, Hback⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
  icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
  wp_auto
  ihave Hp := Hpc $$ Hpn Hpa
  ihave Hq := Hqc $$ Hqn Hqa
  ihave Hr := Hrc $$ Hrn Hra
  icases Hback $$ Hp Hq Hr with ⟨Hp, Hq, Hr⟩
  have frame := division_frame (GF := GF) slice.nil a.abs' b.abs' c.abs' [] ws xs ys dx dy
    (fun h => .inr (ax h)) (fun h => .inr (ay h))
  have call := div null (W64 0) _ _ _ _ _ _ _ _ bx.2.1 cy.2.1 (nonempty_divisor _ _ _ cy.1 hne) (by rw [← divisor_value _ _ _ cy.1]; exact ok) frame
  simp only [optionalStack, ↓reduceIte] at call
  wp_apply call $$ [Hws Hwc Hx Hy] as %s %t ⟨%qs, %rs, -, ⟨Hx, Hy⟩, -, -, -, Hqs, Hqc, %hv⟩
  · iframe Hws Hwc Hx Hy
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  ihave %ls := ownSlice_len $$ Hqs
  have hq := (truncated_values _ _ _ _ _ _ _ _ bx.1 cy.1 hv.2.2.1 hv.2.2.2).2
  wp_if_destruct
  · obtain ⟨b', hb, nb, eqb⟩ := updated_header (GF := GF) _ _ _ _ _ _ _ aq t t
    obtain ⟨c', hc, nc, eqc⟩ := updated_header (GF := GF) _ _ _ _ _ _ _ ar t t
    have borrow := borrow_single_headers (GF := GF) _ _ _ _ _ _ _ _ hb hc
    rw [← eqb, ← eqc] at borrow
    icases borrow $$ [$Hp $Hq $Hr] with ⟨Hp, Hq, Hr, Hback⟩
    icases readIntHeader _ _ _ $$ Hq with ⟨Hqn, Hqa, Hqc⟩
    icases readIntHeader _ _ _ $$ Hr with ⟨Hrn, Hra, Hrc⟩
    wp_auto
    ihave Hq := Hqc $$ Hqn Hqa
    ihave Hr := Hrc $$ Hrn Hra
    icases Hback $$ Hp Hq Hr with ⟨Hp, Hq, Hr⟩
    wp_auto
    iapply HΦ
    ihave Hq := Hkx $$ Hq Hx
    ihave Hr := Hky $$ Hr Hy
    iframe Hq Hr
    unfold ownInt
    iexists _, rs
    iframe
    ipureintro
    refine ⟨?_, hv.2.1, ?_⟩
    · simpa [nb] using hq
    intro h
    have : 0 < rs.length := by word
    simp [h] at this
  iapply HΦ
  ihave Hq := Hkx $$ Hq Hx
  ihave Hr := Hky $$ Hr Hy
  iframe Hq Hr
  unfold ownInt
  iexists _, rs
  iframe
  ipureintro
  have he : rs = [] := List.length_eq_zero_iff.mp (by word)
  exact ⟨by simpa [he, natValue] using hq, hv.2.1, fun _ => rfl⟩

theorem wp_remainderFor {P : Int → Prop} (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) (ok : P y.natAbs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Rem")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x.tmod y) ∗ keptInputs p q r x y }} := by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  icases share_binary p q r x y $$ H with ⟨%z, %d, %e, H, Hback⟩
  wp_apply wp_remainderSharesFor div p q r z x y d e hne ok $$ [$H] as ⟨Hp, Hk⟩
  iapply HΦ; iframe Hp; iapply Hback $$ Hk

theorem wp_remainder (div : magnitudeDiv (GF := GF) (hG := hG))
    (p q r : Loc) (x y : Int) (hne : y ≠ 0) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Rem")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x.tmod y) ∗ keptInputs p q r x y }} :=
  wp_remainderFor (magnitudeDiv.unrestricted div) p q r x y hne trivial

end Perennial.math.big
