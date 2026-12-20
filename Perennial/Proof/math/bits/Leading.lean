/-
Relating bit length to the normalization shift for unsigned division.
-/
module

public import Perennial.Proof.math.bits.Base

@[expose] public section

namespace Perennial.math.bits

theorem leading_bound (x l : w64) (hl : uint.Z l ≤ 64 ∧ uint.Z x < 2 ^ uint.nat l ∧
    (x = 0 ∨ 2 ^ uint.nat l ≤ 2 * uint.Z x) ∧ (x = 0 → l = 0)) :
    (x = 0 ∧ W64 64 - l = W64 64) ∨
    (uint.Z (W64 64 - l) < 64 ∧ 2 ^ 63 ≤ uint.Z x * 2 ^ uint.nat (W64 64 - l) ∧
      uint.Z x * 2 ^ uint.nat (W64 64 - l) < 2 ^ 64) := by
  rcases hl with ⟨hl, hu, hx | hd, hz⟩
  · exact .inl ⟨hx, by rw [hz hx]; rfl⟩
  have hpos : 0 < uint.Z l := by
    apply Classical.byContradiction
    intro h
    rw [show uint.nat l = 0 by word, Int.pow_zero] at hu hd
    omega
  let s := W64 64 - l
  have hp : 0 < (2 : Int) ^ uint.nat s := Int.pow_pos (by decide)
  have he : (2 : Int) ^ uint.nat l * 2 ^ uint.nat s = 2 ^ 64 := by
    rw [← Int.pow_add, show uint.nat l + uint.nat s = 64 by unfold s; word]
  have h₁ := Int.mul_lt_mul_of_pos_right hu hp
  have h₂ := Int.mul_le_mul_of_nonneg_right hd (Int.le_of_lt hp)
  rw [he] at h₁ h₂
  rw [Int.mul_assoc] at h₂
  exact .inr ⟨by word, by change _ ≤ uint.Z x * 2 ^ uint.nat s; omega, h₁⟩

end Perennial.math.bits
