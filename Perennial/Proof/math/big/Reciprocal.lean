/-
The scaled reciprocal used by math/big.divWW.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

def reciprocal (x m : w64) : Prop :=
  ∃ s : w64, (uint.Z s < 64 ∧ 2^63 ≤ uint.Z x * 2 ^ uint.nat s ∧ uint.Z x * 2 ^ uint.nat s < 2^64) ∧
    (uint.Z m + 2^64) * uint.Z (x <<< s) < 2^128 ∧
    2^128 ≤ (uint.Z m + 2^64 + 1) * uint.Z (x <<< s)

theorem reciprocal_at {x m s : w64} (hm : reciprocal x m)
    (hs : uint.Z s < 64 ∧ 2^63 ≤ uint.Z x * 2 ^ uint.nat s ∧ uint.Z x * 2 ^ uint.nat s < 2^64) :
    (uint.Z m + 2^64) * uint.Z (x <<< s) < 2^128 ∧
    2^128 ≤ (uint.Z m + 2^64 + 1) * uint.Z (x <<< s) := by
  obtain ⟨t, ht, he⟩ := hm
  have mono (a b : Nat) (ha : 2^63 ≤ uint.Z x * 2^a) (hb : uint.Z x * 2^b < 2^64) : b ≤ a := by
    apply Classical.byContradiction
    intro hn
    have hp : (2 : Int)^(a+1) ≤ 2^b := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1 ≤ b by omega)
    have := Int.mul_le_mul_of_nonneg_left hp (show 0 ≤ uint.Z x by word)
    rw [Int.pow_succ, ← Int.mul_assoc] at this
    omega
  have := mono _ _ hs.2.1 ht.2.2
  have := mono _ _ ht.2.1 hs.2.2
  rwa [show s = t by word]

/-- The high half of the reciprocal product underestimates the quotient.
Its residual is strictly below one word plus the divisor. -/
theorem reciprocal_residual (u v d m low : w64) (q : Int)
    (hu : uint.Z u < uint.Z d)
    (hm : (uint.Z m + 2^64) * uint.Z d < 2^128 ∧
      2^128 ≤ (uint.Z m + 2^64 + 1) * uint.Z d)
    (hq : q * 2^64 + uint.Z low = (uint.Z m + 2^64) * uint.Z u + uint.Z v) :
    q < 2^64 ∧ 0 ≤ uint.Z u * 2^64 + uint.Z v - q * uint.Z d ∧
      uint.Z u * 2^64 + uint.Z v - q * uint.Z d < 2^64 + uint.Z d := by
  let e := 2^128 - (uint.Z m + 2^64) * uint.Z d
  rw [Int.add_mul _ 1, Int.one_mul] at hm
  have he : 0 ≤ e ∧ e ≤ uint.Z d := by unfold e; omega
  have h₁ := Int.mul_le_mul_of_nonneg_left he.2 (show 0 ≤ uint.Z u by word)
  have h₂ := Int.mul_lt_mul_of_pos_right (show uint.Z u < 2^64 by word) (show 0 < uint.Z d by word)
  have h₃ := Int.mul_le_mul_of_nonneg_right (show uint.Z v ≤ 2^64 by word) (show 0 ≤ 2^64 - uint.Z d by word)
  have h₄ := Int.mul_le_mul_of_nonneg_right (show uint.Z low ≤ 2^64 by word) (show 0 ≤ uint.Z d by word)
  have h₅ := Int.mul_nonneg (show 0 ≤ uint.Z u by word) he.1
  have h₆ := Int.mul_nonneg (show 0 ≤ uint.Z v by word) (show 0 ≤ 2^64 - uint.Z d by word)
  have h₇ := Int.mul_nonneg (show 0 ≤ uint.Z low by word) (show 0 ≤ uint.Z d by word)
  have eq : (uint.Z u * 2^64 + uint.Z v - q * uint.Z d) * 2^64 =
      uint.Z u * e + uint.Z v * (2^64 - uint.Z d) + uint.Z low * uint.Z d := by
    unfold e
    grind
  have hq0 : 0 ≤ uint.Z u * 2^64 + uint.Z v - q * uint.Z d := by omega
  refine ⟨?_, hq0, by omega⟩
  apply Classical.byContradiction
  intro hn
  have := Int.mul_le_mul_of_nonneg_right (show 2^64 ≤ q by omega) (show 0 ≤ uint.Z d by word)
  have : uint.Z v < 2^64 := by word
  omega

/-- Combine the two adds and the two subtracts, ruling out overflow of
the estimated quotient and underflow of the double-word remainder. -/
theorem reciprocal_step (u v d m hi lo low c q f dq₁ dq₀ r₀ b r₁ g : w64)
    (hu : uint.Z u < uint.Z d)
    (hm : (uint.Z m + 2^64) * uint.Z d < 2^128 ∧
      2^128 ≤ (uint.Z m + 2^64 + 1) * uint.Z d)
    (hp : uint.Z lo + 2^64 * uint.Z hi = uint.Z m * uint.Z u)
    (ha : uint.Z low + 2^64 * uint.Z c = uint.Z lo + uint.Z v + uint.Z (W64 0))
    (hq : uint.Z q + 2^64 * uint.Z f = uint.Z hi + uint.Z u + uint.Z c)
    (hd : uint.Z dq₀ + 2^64 * uint.Z dq₁ = uint.Z d * uint.Z q)
    (hs : uint.Z r₀ - 2^64 * uint.Z b = uint.Z v - uint.Z dq₀ - uint.Z (W64 0))
    (hr : uint.Z r₁ - 2^64 * uint.Z g = uint.Z u - uint.Z dq₁ - uint.Z b) :
    uint.Z u * 2^64 + uint.Z v = uint.Z q * uint.Z d + (uint.Z r₁ * 2^64 + uint.Z r₀) ∧
      uint.Z r₁ * 2^64 + uint.Z r₀ < 2^64 + uint.Z d := by
  rw [show uint.Z (W64 0) = 0 from rfl] at ha hs
  have he := reciprocal_residual u v d m low (uint.Z q + 2^64 * uint.Z f) hu hm (by
    rw [Int.add_mul (uint.Z m)]; omega)
  have hf : uint.Z f = 0 := by have := he.1; word
  rw [hf, Int.mul_zero, Int.add_zero] at he
  rw [Int.mul_comm (uint.Z d)] at hd
  have : uint.Z r₀ < 2^64 := by word
  have : uint.Z r₁ < 2^64 := by word
  have : 0 ≤ uint.Z g := by word
  omega

theorem correct_digit (u v d q : w64) (r : Int)
    (hu : uint.Z u < uint.Z d)
    (he : uint.Z u * 2^64 + uint.Z v = uint.Z q * uint.Z d + r) (hr : uint.Z d ≤ r) :
    uint.Z u * 2^64 + uint.Z v = uint.Z (q + W64 1) * uint.Z d + (r - uint.Z d) := by
  have hq : uint.Z q + 1 < 2^64 := by
    apply Classical.byContradiction
    intro hn
    have := Int.mul_le_mul_of_nonneg_right (show 2^64 ≤ uint.Z q + 1 by omega) (show 0 ≤ uint.Z d by word)
    rw [Int.add_mul, Int.one_mul] at this
    have : uint.Z v < 2^64 := by word
    omega
  rw [show uint.Z (q + W64 1) = uint.Z q + 1 by word, Int.add_mul, Int.one_mul]
  omega

theorem correct_high (u v d q r₁ r₀ : w64) (hu : uint.Z u < uint.Z d)
    (he : uint.Z u * 2^64 + uint.Z v = uint.Z q * uint.Z d + (uint.Z r₁ * 2^64 + uint.Z r₀))
    (hr : uint.Z r₁ * 2^64 + uint.Z r₀ < 2^64 + uint.Z d) (hne : r₁ ≠ W64 0) :
    uint.Z u * 2^64 + uint.Z v = uint.Z (q + W64 1) * uint.Z d + uint.Z (r₀ - d) := by
  have hc : uint.Z (r₀ - d) = (uint.Z r₁ * 2^64 + uint.Z r₀) - uint.Z d := by word
  rw [hc]
  exact correct_digit _ _ _ _ _ hu he (by word)

end Perennial.math.big
