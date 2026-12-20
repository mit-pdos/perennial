/-
Signed addition and subtraction with read-only arguments.
-/
module

public import Perennial.Proof.math.big.ArithmeticInputs
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.wp_add_framed
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (p q r : Loc) (x y : _root_.Int) (R : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.arithmeticInputs p q r x y R }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Add")) (Val #q)) (Val #r))
    {{ RET #p; math.big.ownInt p (x + y) ∗ R }} := by
  wp_start as H
  iunfold arithmeticInputs at H
  icases H with
    ⟨%a, %b, %c, %ws, %xs, %ys, %dx, %dy, %fq, %fr, Hq, Hr, Hws, Hwc, Hx, Hy, Hclose,
      %ax, %ay, %nx, %ny, %hx, %hy⟩
  ihave %hq := typedPointsto_not_null $$ Hq
  ihave %hr := typedPointsto_not_null $$ Hr
  ihave Hq := typedPointsto_split _ _ _ $$ Hq
  ihave Hr := typedPointsto_split _ _ _ $$ Hr
  simp only [TypedPointsto.typedPointstoDef]
  icases Hq with ⟨Hqn, Hqa, -⟩
  icases Hr with ⟨Hrn, Hra, -⟩
  wp_auto
  wp_if_destruct
  rotate_left
  -- Compare magnitudes before the two subtraction branches.
  focus
    wp_method_call
    wp_auto
    icases (half_words _ _).1 $$ Hws with ⟨Hs₁, Hs₂⟩
    icases read_operand _ _ _ _ _ ax $$ [$Hs₁ $Hx] with ⟨Hx, Hrx⟩
    icases read_operand _ _ _ _ _ ay $$ [$Hs₂ $Hy] with ⟨Hy, Hry⟩
    wp_apply wp_cmp _ _ xs ys _ _ (fun _ => nx) (fun _ => ny) $$ [$Hx $Hy] as ⟨Hx, Hy⟩
    icases Hrx $$ Hx with ⟨Hs₁, Hx⟩
    icases Hry $$ Hy with ⟨Hs₂, Hy⟩
    ihave Hws := (half_words _ _).2 $$ [$Hs₁ $Hs₂]
    wp_if_destruct
  all_goals
    ihave Hq : (q ↦{fq} b : IProp GF) $$ [Hqn Hqa]
    · iapply typedPointsto_combine _ _ _ hq
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hr : (r ↦{fr} c : IProp GF) $$ [Hrn Hra]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    icases Hclose $$ Hq Hr with ⟨Hp, Hkeep⟩
    wp_method_call
    wp_auto
  focus
    have hle : natValue ys ≤ natValue xs := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
      contradiction
    wp_apply wp_sub _ _ _ ws xs ys dx dy ax ay nx ny hle $$ [$Hws $Hwc $Hx $Hy]
      as %u ⟨%us, Hu, Huc, -, Hx, Hy, %hn⟩
  rotate_left
  focus
    have hle : natValue xs ≤ natValue ys := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_one_of_pos (by omega)] at Hif
      contradiction
    wp_apply wp_sub _ _ _ ws ys xs dy dx ay ax ny nx hle $$ [$Hws $Hwc $Hy $Hx]
      as %u ⟨%us, Hu, Huc, -, Hy, Hx, %hn⟩
  rotate_left
  focus
    wp_apply wp_add _ _ _ ws xs ys dx dy ax ay nx ny a.abs' rfl rfl $$ [$Hws $Hwc $Hx $Hy]
      as %u ⟨%us, Hu, Huc, -, Hx, Hy, %hn⟩
  -- A zero result always clears the sign, including exact cancellation.
  all_goals
    ihave Hkeep := Hkeep $$ Hx Hy
    ihave %hl := ownSlice_len $$ Hu
    wp_if_destruct
    · iapply HΦ
      iframe Hkeep
      unfold ownInt
      iexists _, us
      iframe
      ipureintro
      refine ⟨?_, hn.1, ?_⟩
      · simp only
        grind
      · intro he
        rw [he, List.length_nil] at hl
        exfalso
        word
    · have he : us = [] := List.eq_nil_of_length_eq_zero (by rw [hl.1]; word)
      iapply HΦ
      iframe Hkeep
      unfold ownInt
      iexists _, us
      iframe
      ipureintro
      refine ⟨?_, hn.1, fun _ => rfl⟩
      have hv : natValue us = 0 := by rw [he]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind

theorem math.big.wp_sub_framed
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (p q r : Loc) (x y : _root_.Int) (R : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.arithmeticInputs p q r x y R }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Sub")) (Val #q)) (Val #r))
    {{ RET #p; math.big.ownInt p (x - y) ∗ R }} := by
  wp_start as H
  iunfold arithmeticInputs at H
  icases H with
    ⟨%a, %b, %c, %ws, %xs, %ys, %dx, %dy, %fq, %fr, Hq, Hr, Hws, Hwc, Hx, Hy, Hclose,
      %ax, %ay, %nx, %ny, %hx, %hy⟩
  ihave %hq := typedPointsto_not_null $$ Hq
  ihave %hr := typedPointsto_not_null $$ Hr
  ihave Hq := typedPointsto_split _ _ _ $$ Hq
  ihave Hr := typedPointsto_split _ _ _ $$ Hr
  simp only [TypedPointsto.typedPointstoDef]
  icases Hq with ⟨Hqn, Hqa, -⟩
  icases Hr with ⟨Hrn, Hra, -⟩
  wp_auto
  wp_if_destruct
  -- Compare magnitudes before the two subtraction branches.
  focus
    wp_method_call
    wp_auto
    icases (half_words _ _).1 $$ Hws with ⟨Hs₁, Hs₂⟩
    icases read_operand _ _ _ _ _ ax $$ [$Hs₁ $Hx] with ⟨Hx, Hrx⟩
    icases read_operand _ _ _ _ _ ay $$ [$Hs₂ $Hy] with ⟨Hy, Hry⟩
    wp_apply wp_cmp _ _ xs ys _ _ (fun _ => nx) (fun _ => ny) $$ [$Hx $Hy] as ⟨Hx, Hy⟩
    icases Hrx $$ Hx with ⟨Hs₁, Hx⟩
    icases Hry $$ Hy with ⟨Hs₂, Hy⟩
    ihave Hws := (half_words _ _).2 $$ [$Hs₁ $Hs₂]
    wp_if_destruct
  all_goals
    ihave Hq : (q ↦{fq} b : IProp GF) $$ [Hqn Hqa]
    · iapply typedPointsto_combine _ _ _ hq
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hr : (r ↦{fr} c : IProp GF) $$ [Hrn Hra]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    icases Hclose $$ Hq Hr with ⟨Hp, Hkeep⟩
    wp_method_call
    wp_auto
  focus
    have hle : natValue ys ≤ natValue xs := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
      contradiction
    wp_apply wp_sub _ _ _ ws xs ys dx dy ax ay nx ny hle $$ [$Hws $Hwc $Hx $Hy]
      as %u ⟨%us, Hu, Huc, -, Hx, Hy, %hn⟩
  rotate_left
  focus
    have hle : natValue xs ≤ natValue ys := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_one_of_pos (by omega)] at Hif
      contradiction
    wp_apply wp_sub _ _ _ ws ys xs dy dx ay ax ny nx hle $$ [$Hws $Hwc $Hy $Hx]
      as %u ⟨%us, Hu, Huc, -, Hy, Hx, %hn⟩
  rotate_left
  focus
    wp_apply wp_add _ _ _ ws xs ys dx dy ax ay nx ny a.abs' rfl rfl $$ [$Hws $Hwc $Hx $Hy]
      as %u ⟨%us, Hu, Huc, -, Hx, Hy, %hn⟩
  -- A zero result always clears the sign, including exact cancellation.
  all_goals
    ihave Hkeep := Hkeep $$ Hx Hy
    ihave %hl := ownSlice_len $$ Hu
    wp_if_destruct
    · iapply HΦ
      iframe Hkeep
      unfold ownInt
      iexists _, us
      iframe
      ipureintro
      refine ⟨?_, hn.1, ?_⟩
      · simp only
        grind
      · intro he
        rw [he, List.length_nil] at hl
        exfalso
        word
    · have he : us = [] := List.eq_nil_of_length_eq_zero (by rw [hl.1]; word)
      iapply HΦ
      iframe Hkeep
      unfold ownInt
      iexists _, us
      iframe
      ipureintro
      refine ⟨?_, hn.1, fun _ => rfl⟩
      have hv : natValue us = 0 := by rw [he]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      grind

end proof

end Perennial
