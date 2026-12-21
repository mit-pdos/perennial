/-
Carry bounds for the word products in multiword multiplication.
-/
module

public import Perennial.Proof.math.big.Vector

@[expose] public section

namespace Perennial.math.big

theorem product_bound (x y a b : w64) :
    uint.Z x * uint.Z y + uint.Z a + uint.Z b < 2 ^ 64 * 2 ^ 64 := by
  have hx : uint.Z x ≤ 2 ^ 64 - 1 := by word
  have hy : uint.Z y ≤ 2 ^ 64 - 1 := by word
  have ha : uint.Z a ≤ 2 ^ 64 - 1 := by word
  have hb : uint.Z b ≤ 2 ^ 64 - 1 := by word
  have := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ uint.Z y by word)
  omega

theorem split_product (x y : w64) :
    uint.Z (x * y) + 2 ^ 64 * uint.Z (W64 (uint.Z x * uint.Z y / 2 ^ 64)) =
      uint.Z x * uint.Z y := by
  have hb := product_bound x y (W64 0) (W64 0)
  have hp := Int.mul_nonneg (show 0 ≤ uint.Z x by word) (show 0 ≤ uint.Z y by word)
  have hl : uint.Z (x * y) = (uint.Z x * uint.Z y) % 2 ^ 64 := by
    unfold uint.Z
    rw [BitVec.toNat_mul]
    rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow]
    rfl
  have hh : uint.Z (W64 (uint.Z x * uint.Z y / 2 ^ 64)) = uint.Z x * uint.Z y / 2 ^ 64 := by
    rw [show uint.Z (W64 0) = 0 from rfl] at hb
    word
  rw [hl, hh, Int.emod_add_mul_ediv]

theorem product_carry (x y a b hi lo c r : w64)
    (hp : uint.Z lo + 2 ^ 64 * uint.Z hi = uint.Z x * uint.Z y + uint.Z a)
    (hr : uint.Z r + 2 ^ 64 * uint.Z c = uint.Z lo + uint.Z b + uint.Z (W64 0)) :
    uint.Z r + 2 ^ 64 * uint.Z (hi + c) = uint.Z x * uint.Z y + uint.Z a + uint.Z b := by
  rw [show uint.Z (W64 0) = 0 from rfl] at hr
  have hb := product_bound x y a b
  have hr0 : 0 ≤ uint.Z r := by word
  have hc : uint.Z hi + uint.Z c < 2 ^ 64 := by omega
  rw [show uint.Z (hi + c) = uint.Z hi + uint.Z c by word]
  omega

end Perennial.math.big
