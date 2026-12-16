/-
Trial quotient digits in math/big.nat.divBasic. The loop compares the
three leading dividend words against the two leading divisor words.
-/
module

public import Perennial.Proof.math.big.Carry
public import Perennial.Proof.math.big.Bitwise

@[expose] public section

namespace Perennial.math.big

def topTwo (a b : w64) : Int := uint.Z a * 2^64 + uint.Z b

def topThree (h l t : w64) : Int := topTwo h l * 2^64 + uint.Z t

/-- Allow for the unknown low digits of both numbers. The last clause
ensures the product fits when the high dividend word is implicit. -/
def trialDigit (h l t a b q : w64) : Prop :=
  (uint.Z q - 1) * (topTwo a b + 1) ≤ topThree h l t ∧
  topThree h l t < (uint.Z q + 1) * topTwo a b ∧
  (h = W64 0 → uint.Z q ≤ 1)

/-- Saturation when the high words agree. The upper bound uses the
long division invariant on the entire dividend, including its low digits. -/
theorem trial_saturated (h l t a b : w64) (ha : 2^63 ≤ uint.Z a) (he : h = a) :
    (uint.Z (W64 18446744073709551615) - 1) * (topTwo a b + 1) ≤ topThree h l t ∧
    (h = W64 0 → uint.Z (W64 18446744073709551615) ≤ 1) := by
  unfold topThree topTwo
  rw [show uint.Z (W64 18446744073709551615) = 2^64-1 from rfl]
  word

/-- r is the residual from the division by the leading divisor word.
The estimate can still be high, but cannot be too low. -/
def refining (h l t a b q r : w64) : Prop :=
  topTwo h l = uint.Z q * uint.Z a + uint.Z r ∧
  topThree h l t < (uint.Z q + 1) * topTwo a b

theorem refining_start (h l t a b q r : w64)
    (he : topTwo h l = uint.Z q * uint.Z a + uint.Z r)
    (hr : uint.Z r < uint.Z a) : refining h l t a b q r := by
  refine ⟨he, ?_⟩
  have := Int.mul_nonneg (show 0 ≤ uint.Z q + 1 by word) (show 0 ≤ uint.Z b by word)
  have : uint.Z t < 2^64 := by word
  rw [topThree, he, topTwo, Int.mul_add, ← Int.mul_assoc, Int.add_mul _ 1, Int.one_mul]
  omega

theorem trial_exact (h l t a b q : w64) (ha : 2^63 ≤ uint.Z a)
    (hl : uint.Z q * topTwo a b ≤ topThree h l t)
    (hu : topThree h l t < (uint.Z q + 1) * topTwo a b) :
    trialDigit h l t a b q := by
  have hq : uint.Z q < 2^64 := by word
  have hd : 2^127 ≤ topTwo a b := by unfold topTwo; word
  refine ⟨?_, hu, ?_⟩
  · rw [Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_one]; omega
  intro hz
  have ht : topThree h l t < 2^128 := by unfold topThree topTwo; word
  have := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ uint.Z q by word)
  omega

namespace refining
variable {h l t a b q r : w64} (e : refining h l t a b q r)
include e

theorem guard :
    topTwo r t < uint.Z q * uint.Z b ↔ topThree h l t < uint.Z q * topTwo a b := by
  rw [topThree, e.1, topTwo, topTwo, Int.mul_add, ← Int.mul_assoc]
  omega

theorem finish (ha : 2^63 ≤ uint.Z a) (hg : ¬topTwo r t < uint.Z q * uint.Z b) :
    trialDigit h l t a b q :=
  trial_exact h l t a b q ha (Int.le_of_not_gt (fun h => hg (e.guard.mpr h))) e.2

theorem decrease (hg : topTwo r t < uint.Z q * uint.Z b) :
    topTwo h l = uint.Z (q - W64 1) * uint.Z a + (uint.Z r + uint.Z a) ∧
    topThree h l t < (uint.Z (q - W64 1) + 1) * topTwo a b := by
  have hp : 0 < uint.Z q := by
    by_cases hz : uint.Z q = 0
    · rw [hz, Int.zero_mul, topTwo] at hg; word
    word
  rw [show uint.Z (q - W64 1) = uint.Z q - 1 by word, Int.sub_add_cancel, Int.sub_mul, Int.one_mul]
  exact ⟨by have := e.1; omega, e.guard.mp hg⟩

theorem next (hg : topTwo r t < uint.Z q * uint.Z b) (hr : ¬uint.Z (r + a) < uint.Z r) :
    refining h l t a b (q - W64 1) (r + a) := by
  unfold refining
  rw [show uint.Z (r + a) = uint.Z r + uint.Z a by word]
  exact e.decrease hg

theorem overflow (ha : 2^63 ≤ uint.Z a) (hg : topTwo r t < uint.Z q * uint.Z b)
    (hr : uint.Z (r + a) < uint.Z r) : trialDigit h l t a b (q - W64 1) := by
  obtain ⟨he, hu⟩ := e.decrease hg
  apply trial_exact h l t a b _ ha _ hu
  have hm := Int.mul_le_mul_of_nonneg_left (show uint.Z b ≤ 2^64 by word)
    (show 0 ≤ uint.Z (q - W64 1) by word)
  have hq : uint.Z (q - W64 1) < 2^64 := by word
  have : 2^64 ≤ uint.Z r + uint.Z a := by word
  have : 0 ≤ uint.Z t := by word
  rw [topThree, he, topTwo, Int.mul_add, ← Int.mul_assoc]
  omega

end refining

theorem radix_pos (k : Nat) : 0 < radix k := Int.pow_pos (by decide)

theorem suffix_bounds (ws : List w64) (i k : Nat) :
    radix k * natValue (ws.drop (i+k)) ≤ natValue (ws.drop i) ∧
    natValue (ws.drop i) < radix k * (natValue (ws.drop (i+k)) + 1) := by
  rw [← List.drop_drop, Int.mul_add, Int.mul_one]
  generalize ws.drop i = xs
  by_cases h : k ≤ xs.length
  · have hl : (xs.take k).length = k := by simp [Nat.min_eq_left h]
    have he := natValue_append (xs.take k) (xs.drop k)
    rw [List.take_append_drop, hl] at he
    have := natValue_nonneg (xs.take k)
    have ht := natValue_lt_radix (xs.take k)
    rw [hl] at ht
    omega
  rw [List.drop_eq_nil_of_le (by omega), natValue, Int.mul_zero]
  have := natValue_nonneg xs
  have := natValue_lt_radix xs
  have : radix xs.length ≤ radix k := by
    unfold radix
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2^64) (show xs.length ≤ k by omega)
  omega

theorem suffix_digit (ws : List w64) (i : Nat) :
    natValue (ws.drop i) = uint.Z (wordAt ws i) + 2^64 * natValue (ws.drop (i+1)) := by
  by_cases h : i < ws.length
  · rw [List.drop_eq_getElem_cons h, natValue, wordAt_eq _ _ h]
  rw [wordAt_zero _ _ (by omega), List.drop_eq_nil_of_le (by omega),
    List.drop_eq_nil_of_le (by omega), natValue, show uint.Z (W64 0) = 0 from rfl]; omega

structure TrialWindow (u v : Int) (h l t a b : w64) (k : Nat) : Prop where
  fits : u < 2^64 * v
  norm : 2^63 ≤ uint.Z a
  dividend : radix k * topThree h l t ≤ u ∧ u < radix k * (topThree h l t + 1)
  divisor : radix k * topTwo a b ≤ v ∧ v < radix k * (topTwo a b + 1)

theorem trial_window (us vs : List w64) (j k : Nat) (h : w64)
    (hn : vs.length = k + 2) (ha : 2^63 ≤ uint.Z (wordAt vs (k+1)))
    (he : natValue (us.drop (j+vs.length)) = uint.Z h)
    (hu : natValue (us.drop (j+1)) < natValue vs) :
    TrialWindow (natValue (us.drop j)) (natValue vs) h (wordAt us (j+k+1))
      (wordAt us (j+k)) (wordAt vs (k+1)) (wordAt vs k) k := by
  have hv : natValue (vs.drop k) = topTwo (wordAt vs (k+1)) (wordAt vs k) := by
    rw [suffix_digit vs k, suffix_digit vs (k+1), List.drop_eq_nil_of_le (by omega),
      natValue, topTwo]; omega
  have hw : natValue (us.drop (j+k)) = topThree h (wordAt us (j+k+1)) (wordAt us (j+k)) := by
    rw [suffix_digit us (j+k), suffix_digit us (j+k+1),
      show j+k+1+1 = j+vs.length by omega, he, topThree, topTwo]; omega
  refine ⟨?_, ha, ?_, ?_⟩
  · rw [suffix_digit us j]
    have : uint.Z (wordAt us j) < 2^64 := by word
    omega
  · rw [← hw]; exact suffix_bounds us j k
  rw [← hv]
  simpa using suffix_bounds vs 0 k

namespace TrialWindow
variable {u v : Int} {h l t a b : w64} {k : Nat} (w : TrialWindow u v h l t a b k)
include w

theorem high : uint.Z h ≤ uint.Z a := by
  have hp := radix_pos k
  have hh := w.dividend.1
  have hu := w.fits
  have hv := w.divisor.2
  have hlt : topThree h l t < 2^64 * (topTwo a b + 1) := by
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hp)
    rw [Int.mul_left_comm (radix k)]; omega
  unfold topThree topTwo at hlt
  word

/-- The product is at most one divisor too large. The first iteration
with a zero high word never needs an extra word for the product. -/
theorem bound (q : w64) (ht : (h = a ∧ q = W64 18446744073709551615) ∨ trialDigit h l t a b q) :
    (uint.Z q - 1) * v ≤ u ∧ u < (uint.Z q + 1) * v ∧ (h = W64 0 → uint.Z q ≤ 1) := by
  have hp := radix_pos k
  have hu := w.dividend
  have hv := w.divisor
  have hb : (uint.Z q - 1) * (topTwo a b + 1) ≤ topThree h l t ∧ (h = W64 0 → uint.Z q ≤ 1) := by
    rcases ht with ⟨he, rfl⟩ | ht
    · exact trial_saturated h l t a b w.norm he
    exact ⟨ht.1, ht.2.2⟩
  refine ⟨?_, ?_, hb.2⟩
  · by_cases hq : 0 ≤ uint.Z q - 1
    · have h₁ := Int.mul_le_mul_of_nonneg_left hb.1 (Int.le_of_lt hp)
      rw [Int.mul_left_comm] at h₁
      have := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hv.2) hq
      omega
    have h₁ := Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ topThree h l t by unfold topThree topTwo; word)
    have h₂ := Int.mul_nonneg (Int.le_of_lt hp) (show 0 ≤ topTwo a b by unfold topTwo; word)
    have := Int.mul_nonneg (show 0 ≤ 1 - uint.Z q by omega) (show 0 ≤ v by omega)
    rw [Int.sub_mul, Int.one_mul] at this
    rw [Int.sub_mul, Int.one_mul]; omega
  rcases ht with ⟨-, rfl⟩ | ht
  · exact w.fits
  have h₁ := Int.mul_le_mul_of_nonneg_left (show topThree h l t + 1 ≤ (uint.Z q + 1) * topTwo a b
    by have := ht.2.1; omega) (Int.le_of_lt hp)
  rw [Int.mul_left_comm (radix k) (uint.Z q + 1)] at h₁
  have := Int.mul_le_mul_of_nonneg_left hv.1 (show 0 ≤ uint.Z q + 1 by word)
  omega

end TrialWindow
end Perennial.math.big
