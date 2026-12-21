/-
Scaling both operands by the leading zero count of the divisor in nat.divLarge.
-/
module

public import Perennial.Proof.math.big.WideDivision

@[expose] public section

namespace Perennial.math.big

theorem top_bounds (xs : List w64) (h : 0 < xs.length) :
    radix (xs.length-1) * uint.Z (wordAt xs (xs.length-1)) ≤ natValue xs ∧
    natValue xs < radix (xs.length-1) * (uint.Z (wordAt xs (xs.length-1)) + 1) := by
  have he := suffix_bounds xs 0 (xs.length-1)
  rw [Nat.zero_add, List.drop_zero, suffix_digit, Nat.sub_add_cancel h, List.drop_length,
    natValue, Int.mul_zero, Int.add_zero] at he
  exact he

/-- A normalized divisor needs no extra word after the shift determined by nlz. -/
theorem scale_bounds (vs : List w64) (s : Nat) (hn : 0 < vs.length)
    (hlo : 2^63 ≤ uint.Z (wordAt vs (vs.length-1)) * 2^s)
    (hhi : uint.Z (wordAt vs (vs.length-1)) * 2^s < 2^64) (hs : s < 64) :
    radix vs.length ≤ 2 * (natValue vs * 2^s) ∧ natValue vs * 2^s < radix vs.length := by
  obtain ⟨hl, hh⟩ := top_bounds vs (by omega)
  have he := radix_succ (vs.length-1)
  rw [Nat.sub_add_cancel (by omega)] at he
  have hp := radix_pos (vs.length-1)
  have ht : (0 : Int) < 2^s := Int.pow_pos (by decide)
  have hu : (uint.Z (wordAt vs (vs.length-1)) + 1) * 2^s ≤ 2^64 := by
    have eq : (2 : Int)^64 = 2^(64-s) * 2^s := by
      rw [← Int.pow_add, Nat.sub_add_cancel (by omega)]
    rw [eq] at hhi ⊢
    exact Int.mul_le_mul_of_nonneg_right (by
      have := Int.lt_of_mul_lt_mul_right hhi (Int.le_of_lt ht)
      omega) (Int.le_of_lt ht)
  have h1 := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt ht)
  have h2 := Int.mul_lt_mul_of_pos_right hh ht
  rw [Int.mul_assoc] at h1 h2
  have := Int.mul_le_mul_of_nonneg_left hlo (Int.le_of_lt hp)
  have := Int.mul_le_mul_of_nonneg_left hu (Int.le_of_lt hp)
  omega

theorem scaled_words (vs rs : List w64) (s : Nat) (c : w64)
    (hn : 2 ≤ vs.length) (hl : rs.length = vs.length)
    (hb : radix vs.length ≤ 2 * (natValue vs * 2^s) ∧ natValue vs * 2^s < radix vs.length)
    (he : natValue rs + radix vs.length * uint.Z c = natValue vs * 2^s) :
    scaledDivisor rs ∧ natValue rs = natValue vs * 2^s := by
  have hz : uint.Z c = 0 := by
    have hc : 0 ≤ uint.Z c := by word
    apply Classical.byContradiction; intro h
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ uint.Z c by omega) (Int.le_of_lt (radix_pos vs.length))
    have := natValue_nonneg rs
    omega
  rw [hz, Int.mul_zero, Int.add_zero] at he
  refine ⟨⟨by omega, ?_⟩, he⟩
  have h := (top_bounds rs (by omega)).2
  have hr := radix_succ (rs.length-1)
  rw [Nat.sub_add_cancel (by omega)] at hr
  rw [← hl] at hb
  apply Classical.byContradiction; intro hlt
  have := Int.mul_le_mul_of_nonneg_left
    (show uint.Z (wordAt rs (rs.length-1)) + 1 ≤ 2^63 by omega)
    (Int.le_of_lt (radix_pos (rs.length-1)))
  omega

/-- One extra dividend word accommodates the carry. The original lengths
give a tight size for the quotient even when the shift creates a carry. -/
theorem division_fits (us vs : List w64) (s : Nat)
    (hl : vs.length ≤ us.length) (hn : 2 ≤ vs.length) (hv : natNormalized vs) :
    natValue us * 2^s < radix (us.length - vs.length + 1) * (natValue vs * 2^s) := by
  have ht := (top_bounds vs (by omega)).1
  have hp : 0 < uint.Z (wordAt vs (vs.length-1)) := by
    have hx : vs ≠ [] := by intro he; simp [he] at hn
    rw [natNormalized, List.getLast?_eq_some_getLast hx, List.getLast_eq_getElem] at hv
    rw [wordAt_eq _ _ (by omega)]
    have h : vs[vs.length-1] ≠ W64 0 := fun he => hv (congrArg some he)
    word
  have hlo := Int.mul_le_mul_of_nonneg_left (show 1 ≤ uint.Z (wordAt vs (vs.length-1)) by omega)
    (Int.le_of_lt (radix_pos (vs.length-1)))
  have h := Int.mul_le_mul_of_nonneg_left (show radix (vs.length-1) ≤ natValue vs by omega)
    (Int.le_of_lt (radix_pos (us.length - vs.length + 1)))
  rw [← radix_add, show us.length - vs.length + 1 + (vs.length-1) = us.length by omega] at h
  rw [← Int.mul_assoc]
  exact Int.mul_lt_mul_of_pos_right (Int.lt_of_lt_of_le (natValue_lt_radix us) h)
    (Int.pow_pos (by decide))

/-- The scaled remainder is divisible by the same power of two. -/
theorem division_unscale (u v q r : Int) (s : Nat)
    (he : u * 2^s = q * (v * 2^s) + r) (hr : r < v * 2^s) :
    u = q * v + r / 2^s ∧ r / 2^s < v := by
  have hp : (0 : Int) < 2^s := Int.pow_pos (by decide)
  have h : r = (u - q*v) * 2^s := by
    rw [Int.sub_mul, Int.mul_assoc]
    omega
  rw [h, Int.mul_ediv_cancel _ (by omega)]
  rw [h] at hr
  exact ⟨by omega, Int.lt_of_mul_lt_mul_right hr (Int.le_of_lt hp)⟩

end Perennial.math.big
