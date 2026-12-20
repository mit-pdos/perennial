/- Proof of math/big.Float.Float64. -/
module

public import Perennial.Spec.math.big.Float__Float64
public import Perennial.Spec.math.big.Float__Set
public import Perennial.Spec.math.Inf
public import Perennial.Spec.math.Float64frombits
public import Perennial.Spec.math.big.msb64

@[expose] public section

noncomputable section

namespace Perennial

open math.big
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 8000000 in
theorem math.big.Float.Float64.wp_proof
    (copy : math.big.Float.Set.spec (GF := GF) (hG := hG))
    (inf64 : math.Inf.spec (GF := GF) (hG := hG))
    (fromBits : math.Float64frombits.spec (GF := GF) (hG := hG))
    (top : math.big.msb64.spec (GF := GF) (hG := hG)) :
    math.big.Float.Float64.spec (GF := GF) (hG := hG) := fun p a ws norm pos size form prec ep bound => by
  wp_start as ⟨Hp,Hm⟩
  wp_auto
  rw [decide_eq_true form]; wp_auto
  rw [decide_eq_false (by word)]; wp_auto
  rw [show math.big.Float.mk (W32 (sint.Z (W64 53))) (Perennial.zero_val math.big.Float).mode' (Perennial.zero_val math.big.Float).acc'
    (Perennial.zero_val math.big.Float).form' (Perennial.zero_val math.big.Float).neg' (Perennial.zero_val math.big.Float).mant' (Perennial.zero_val math.big.Float).exp'
    = binary64Target by rfl]
  wp_apply copy r_ptr p a ws norm pos size form prec bound $$ [$r $Hp $Hm] as ⟨Hr,Hp,Hm⟩
  iunfold roundedFloat at Hr
  icases Hr with ⟨%y,Hr,%hy,Ht⟩
  wp_auto
  let b := roundingBits ws
  let e := packedExponent b a.exp'.toNat
  by_cases over : b.carry ∧ a.exp' = W32 (2^31-1)
  focus
    rw [ite_eq_left over]
    icases Ht with %infForm
    rw [decide_eq_true infForm]
    wp_auto
    have large : 1023 < e := by unfold e packedExponent; have := over.2; word
  rotate_left
  focus
    rw [ite_eq_right over]
    icases Ht with ⟨Ht,%yr⟩
    rw [decide_eq_false (show y.form' ≠ W8 2 by rw [yr.1]; word)]
    wp_auto
    have ey : sint.Z (y.exp'-W32 1) = (e : Int) := by
      rw [yr.2]
      unfold e packedExponent b
      split
      next h =>
        have ne : a.exp' ≠ W32 (2^31-1) := fun he => over ⟨h,he⟩
        rw [h]; simp only [Bool.toNat_true]; word
      next h =>
        rw [Bool.eq_false_iff.mpr h]; simp only [Bool.toNat_false]; word
    by_cases large : 1023 < e
    case neg =>
      rw [decide_eq_false (by word)]; wp_auto
      rw [packedFloat,ite_eq_right large]
      cases sign : a.neg' <;> wp_auto
      all_goals
        rw [decide_eq_false (by word)]
        wp_auto
        wp_apply top y.mant' [b.word] _ $$ [$Ht] as Ht
        wp_apply fromBits
        rw [hy.2,sign,show sint.Z (y.exp' - W32 1 + W32 1023) = (e : Int) + 1023 by word]
        simp only [Bool.false_eq_true,↓reduceIte,List.getLast?_singleton,Option.getD_some,
          show W64 (2^52-1) = W64 4503599627370495 by decide, show W64 (2^63) = W64 9223372036854775808 by decide,
          show Perennial.zero_val w64 = W64 0 by rfl,e,b]
        iapply HΦ; iframe
    rw [decide_eq_true (by word)]
    wp_auto
  all_goals
    rw [packedFloat,ite_eq_left large]
    unfold Above Below
    cases sign : a.neg' <;> wp_auto
    all_goals
      wp_apply inf64 as %v %hv
      rw [hv]
      simp only [show ¬sint.Z (W64 1) < 0 by decide,show sint.Z (W64 (-1)) < 0 by decide,
        Bool.false_eq_true,↓reduceIte]
      iapply HΦ; iframe

end proof

end Perennial
