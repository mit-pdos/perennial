/-
The proof of `math/big.Int.Or`.
-/
module

public import Perennial.Spec.math.big.Int__Or
public import Perennial.Spec.math.big.nat__or
public import Perennial.Spec.math.big.nat__andNot
public import Perennial.Spec.math.big.nat__and
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.nat__add
public import Perennial.Proof.math.big.Complement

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

theorem math.big.Int.Or.wp_proof
    (wp_or : math.big.nat.or.spec (GF := GF) (hG := hG))
    (wp_andNot : math.big.nat.andNot.spec (GF := GF) (hG := hG))
    (wp_and : math.big.nat.and.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG)) :
    math.big.Int.Or.spec (GF := GF) (hG := hG) := fun p q r x y => by
  wp_start as H
  icases open_binary p q r x y $$ H with
    ⟨%a, %b, %c, %ws, %xs, %ys, %dx, %dy, Hq, Hr, Hws, Hwc, Hx, Hy, Hclose,
      %ax, %ay, %nx, %ny, %hx, %hy, %px, %py, -⟩
  ihave %hq := typedPointsto_not_null $$ Hq
  ihave %hr := typedPointsto_not_null $$ Hr
  ihave Hq := typedPointsto_split _ _ _ $$ Hq
  ihave Hr := typedPointsto_split _ _ _ $$ Hr
  simp only [TypedPointsto.typedPointstoDef]
  icases Hq with ⟨Hqn, Hqa, -⟩
  icases Hr with ⟨Hrn, Hra, -⟩
  wp_auto
  icases natOne_of_init $$ Hpkg with ⟨%one, #Hone, #Hwords⟩
  cases hb : b.neg' <;> cases hc : c.neg'
  all_goals
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hx
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hy
    wp_auto
  rotate_left
  focus
    wp_apply wp_predecessor wp_sub _ _ one ws ys dy ay ny (py hc) $$ [$Hwords $Hws $Hy]
      as %v ⟨%vs, Hws, Hy, Hv, %hv⟩
  rotate_left
  focus
    wp_apply wp_predecessor wp_sub _ _ one ws xs dx ax nx (px hb) $$ [$Hwords $Hws $Hx]
      as %u ⟨%us, Hws, Hx, Hu, %hu⟩
  rotate_left
  focus
    wp_apply wp_predecessor wp_sub _ _ one ws xs dx ax nx (px hb) $$ [$Hwords $Hws $Hx]
      as %u ⟨%us, Hws, Hx, Hu, %hu⟩
    wp_apply wp_predecessor wp_sub _ _ one ws ys dy ay ny (py hc) $$ [$Hwords $Hws $Hy]
      as %v ⟨%vs, Hws, Hy, Hv, %hv⟩
  rotate_left
  all_goals
    ihave Hq : (q ↦{DFrac.own (1 : Qp).half} b : IProp GF) $$ [Hqn Hqa]
    · iapply typedPointsto_combine _ _ _ hq
      simp only [TypedPointsto.typedPointstoDef, hb]
      iframe
    ihave Hr : (r ↦{DFrac.own (1 : Qp).half} c : IProp GF) $$ [Hrn Hra]
    · iapply typedPointsto_combine _ _ _ hr
      simp only [TypedPointsto.typedPointstoDef, hc]
      iframe
    icases Hclose $$ Hq Hr with ⟨Hp, Hkeep⟩
    wp_method_call
    wp_auto
  -- Both nonnegative.
  · wp_apply wp_or _ _ _ ws xs ys dx dy
      ax ay $$ [$Hws $Hwc $Hx $Hy]
      as %t ⟨%ts, Ht, Htc, Hx, Hy, Hold, %ht⟩
    ihave Hkeep := Hkeep $$ Hx Hy
    iapply HΦ
    iexists natValue ts
    iframe Hkeep
    isplitl
    · unfold ownInt
      iexists _, ts
      iframe
      ipureintro
      exact ⟨rfl, ht.1, fun _ => rfl⟩
    ipureintro
    intro i
    rw [hx, hy]
    rw [ht.2 i]
  -- Negative right input.
  · wp_apply wp_andNot _ _ _ ws vs xs (some (DFrac.own 1)) dx
      (by simp [sameInput]) ax $$ [$Hws $Hwc $Hv $Hx]
      as %t ⟨%ts, Ht, Htc, -, Hx, Hold, %ht⟩
    ihave Hkeep := Hkeep $$ Hx Hy
    wp_method_call
    wp_auto
    wp_apply wp_successor wp_add _ _ one ws ts ht.1 $$ [$Hwords $Hold $Ht $Htc]
      as %o ⟨%os, Ho, Hoc, %ho⟩
    have hpos : 0 < natValue os := by have := natValue_nonneg ts; omega
    iapply HΦ
    iexists -natValue os
    iframe Hkeep
    isplitl
    · unfold ownInt
      iexists _, os
      iframe
      ipureintro
      exact ⟨rfl, ho.1, fun h => by rw [h, natValue] at hpos; contradiction⟩
    ipureintro
    intro i
    rw [hx, hy]
    rw [bitSet_neg _ hpos, show natValue os - 1 = natValue ts by omega]
    rw [ht.2 i]
    rw [bitSet_neg _ (py hc), hv.2]
    grind
  -- Negative left input.
  · wp_apply wp_andNot _ _ _ ws us ys (some (DFrac.own 1)) dy
      (by simp [sameInput]) ay $$ [$Hws $Hwc $Hu $Hy]
      as %t ⟨%ts, Ht, Htc, -, Hy, Hold, %ht⟩
    ihave Hkeep := Hkeep $$ Hx Hy
    wp_method_call
    wp_auto
    wp_apply wp_successor wp_add _ _ one ws ts ht.1 $$ [$Hwords $Hold $Ht $Htc]
      as %o ⟨%os, Ho, Hoc, %ho⟩
    have hpos : 0 < natValue os := by have := natValue_nonneg ts; omega
    iapply HΦ
    iexists -natValue os
    iframe Hkeep
    isplitl
    · unfold ownInt
      iexists _, os
      iframe
      ipureintro
      exact ⟨rfl, ho.1, fun h => by rw [h, natValue] at hpos; contradiction⟩
    ipureintro
    intro i
    rw [hx, hy]
    rw [bitSet_neg _ hpos, show natValue os - 1 = natValue ts by omega]
    rw [ht.2 i]
    rw [bitSet_neg _ (px hb), hu.2]
    grind
  -- Both negative.
  · wp_apply wp_and _ _ _ ws us vs (some (DFrac.own 1)) (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput]) $$ [$Hws $Hwc $Hu $Hv]
      as %t ⟨%ts, Ht, Htc, -, -, Hold, %ht⟩
    ihave Hkeep := Hkeep $$ Hx Hy
    wp_method_call
    wp_auto
    wp_apply wp_successor wp_add _ _ one ws ts ht.1 $$ [$Hwords $Hold $Ht $Htc]
      as %o ⟨%os, Ho, Hoc, %ho⟩
    have hpos : 0 < natValue os := by have := natValue_nonneg ts; omega
    iapply HΦ
    iexists -natValue os
    iframe Hkeep
    isplitl
    · unfold ownInt
      iexists _, os
      iframe
      ipureintro
      exact ⟨rfl, ho.1, fun h => by rw [h, natValue] at hpos; contradiction⟩
    ipureintro
    intro i
    rw [hx, hy]
    rw [bitSet_neg _ hpos, show natValue os - 1 = natValue ts by omega]
    rw [ht.2 i]
    rw [bitSet_neg _ (px hb), hu.2]
    rw [bitSet_neg _ (py hc), hv.2]
    grind

end proof

end Perennial
