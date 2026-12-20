/-
The proof of `math/big.Int.Float64`.
-/
module

public import Perennial.Spec.math.big.Int__Float64
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.big.nat__trailingZeroBits
public import Perennial.Spec.math.big.low64
public import Perennial.Spec.math.big.Float__SetInt
public import Perennial.Spec.math.big.Float__Float64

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

set_option maxHeartbeats 8000000 in
theorem math.big.Int.Float64.wp_proof
    (bitlen : math.big.nat.bitLen.spec (GF := GF) (hG := hG))
    (trailing : math.big.nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (low : math.big.low64.spec (GF := GF) (hG := hG))
    (set : math.big.Float.SetInt.spec (GF := GF) (hG := hG))
    (pack : math.big.Float.Float64.spec (GF := GF) (hG := hG)) :
    math.big.Int.Float64.spec (GF := GF) (hG := hG) := fun p x bound => by
  wp_start as H
  iunfold ownInt at H
  icases H with ⟨%a,%ws,Hp,Hws,Hc,%hx,%hw⟩
  have nonneg := natValue_nonneg ws
  have val : (x.natAbs : _root_.Int) = natValue ws := by split at hx <;> omega
  have abs : x.natAbs = (natValue ws).toNat := by omega
  wp_auto
  wp_method_call; wp_auto
  wp_apply bitlen a.abs' ws _ hw.1 $$ [$Hws] as %n ⟨Hws,%hn⟩
  by_cases zero : natValue ws = 0
  · rw [ite_eq_left zero] at hn
    rw [decide_eq_true (by word)]
    unfold math.big.Exact
    wp_auto
    iapply HΦ
    isplitl [Hp Hws Hc]
    · unfold ownInt; iexists a,ws; iframe; ipureintro; exact ⟨hx,hw⟩
    ipureintro
    rw [show x = 0 by omega,integerFloat64,ite_eq_left (by decide)]
    exact ⟨by decide +kernel,rfl⟩
  rw [ite_eq_right zero,← abs] at hn
  have pos : 0 < x.natAbs := by omega
  have sign : a.neg' = decide (x < 0) := by
    cases e : a.neg' <;> rw [e] at hx <;> simp at hx ⊢ <;> omega
  rw [decide_eq_false (by word)]; wp_auto
  wp_bind (If (Val _) _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (directBinary64 x.natAbs))⌝ ∗
    x_ptr ↦ p ∗ p ↦ a ∗ a.abs' ↦* ws))) $$ [x Hp Hws n]
  · by_cases small : sint.Z n ≤ sint.Z (W64 53)
    · rw [decide_eq_true small]; wp_auto
      iframe; ipureintro
      rw [decide_eq_true (show directBinary64 x.natAbs from ⟨by word,by word⟩)]
    rw [decide_eq_false small]; wp_auto
    by_cases fits : sint.Z n < sint.Z (W64 64)
    case neg =>
      rw [decide_eq_false fits]; wp_auto
      iframe; ipureintro
      rw [decide_eq_false (show ¬directBinary64 x.natAbs from fun h => by have := h.1; word)]
    rw [decide_eq_true fits]; wp_auto
    wp_method_call; wp_auto
    wp_apply trailing a.abs' ws _ hw.1 $$ [$Hws] as %t ⟨Hws,%ht⟩
    rw [← val] at ht
    have tz := trailing_bound x.natAbs pos
    iframe; ipureintro
    have eq : (sint.Z (n-t) ≤ sint.Z (W64 53)) = directBinary64 x.natAbs := by
      apply propext
      constructor
      · intro h; exact ⟨by word,by word⟩
      · intro h; have := h.2; word
    simp only [eq]
  iintro %ret ⟨%eq,x,Hp,Hws⟩; subst ret; wp_auto
  by_cases direct : directBinary64 x.natAbs
  · rw [decide_eq_true direct]; wp_auto
    wp_apply low a.abs' ws _ $$ [$Hws] as Hws
    have lt := (Nat.log2_lt (Nat.ne_of_gt pos)).mp direct.1
    let w := ws.headD (W64 0)
    have we : w.toNat = x.natAbs := by
      have := natValue_small ws (by omega)
      unfold w; word
    have rep := exact_integer_rep x.natAbs pos direct.1 direct.2
    rw [← we] at rep
    have decoded := decode_uint64_exact w rep
    ihave H : (ownInt p x : IProp GF) $$ [Hp Hws Hc]
    · unfold ownInt; iexists a,ws; iframe; ipureintro; exact ⟨hx,hw⟩
    unfold math.big.Exact
    simp only [integerFloat64,direct,↓reduceIte,← sign]
    cases e : a.neg'
    · wp_auto
      iapply HΦ; iframe; ipureintro; rw [← we]; exact ⟨decoded,rfl⟩
    wp_auto
    wp_apply wp_float64_neg as %f %hf
    iapply HΦ; iframe; ipureintro
    unfold float64Neg at hf
    rw [ieee754.Format.neg_unseal] at hf
    change float64Encodes (ieee754.binary64.decode (uint64ToFloat64 w)).neg f at hf
    rw [decoded] at hf
    rw [← we]; exact ⟨ieee754.binary64.decode_of_encodes_rep rep hf,rfl⟩
  rw [decide_eq_false direct]; wp_auto
  ihave H : (ownInt p x : IProp GF) $$ [Hp Hws Hc]
  · unfold ownInt; iexists a,ws; iframe; ipureintro; exact ⟨hx,hw⟩
  wp_alloc z as Hz
  wp_auto
  wp_apply set z p x (by omega) bound $$ [$H $Hz] as ⟨Hf,H⟩
  iunfold exactFloat at Hf
  icases Hf with ⟨%y,%ys,Hy,Hm,-,%mant,%sg,%form,-,-,%pr,%ex⟩
  have pad := mant.padding
  have large : 54 ≤ x.natAbs.log2+1 := by
    apply Classical.byContradiction; intro h
    exact direct ⟨by omega,by omega⟩
  have precision : 53 < y.prec'.toNat := by
    rw [pr]; exact Nat.lt_of_lt_of_le (by decide : 53 < 64) (Nat.le_max_right _ _)
  wp_apply pack _ y ys mant.normal mant.length_pos (by omega) form precision (by omega) (by omega)
    $$ [$Hy $Hm] as -
  iapply HΦ; iframe; ipureintro
  rw [integerFloat64,ite_eq_right direct,mant.rounding large,ex,sg]



end proof

end Perennial
