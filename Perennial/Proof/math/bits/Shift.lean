/-
Word arithmetic for shifts across adjacent limbs.
-/
module

public import Perennial.Proof.math.bits.Base

@[expose] public section

namespace Perennial.math.bits

/-- The high and low parts of a shifted word occupy disjoint bits. -/
theorem shift_join (x y s t : w64) (h : s.toNat + t.toNat = 64) :
    uint.Z ((x <<< s) ||| (y >>> t)) =
      2 ^ s.toNat * ((uint.Z x) % 2 ^ t.toNat) + uint.Z (y >>> t) := by
  have hp : (2 : Nat) ^ 64 = 2 ^ s.toNat * 2 ^ t.toNat := by rw [← Nat.pow_add, h]
  have hy := BitVec.toNat_ushiftRight_lt y t.toNat (by omega)
  rw [show 64 - t.toNat = s.toNat by omega] at hy
  unfold uint.Z
  rw [BitVec.toNat_or, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq',
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm x.toNat, hp,
    Nat.mul_mod_mul_left, ← Nat.two_pow_add_eq_or_of_lt hy]
  push_cast
  rfl

theorem shift_split (x s : w64) :
    uint.Z x % 2 ^ s.toNat + 2 ^ s.toNat * uint.Z (x >>> s) = uint.Z x := by
  unfold uint.Z
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact_mod_cast Nat.mod_add_div x.toNat (2 ^ s.toNat)

theorem shift_left_step (x y s t : w64) (h : s.toNat + t.toNat = 64) :
    uint.Z ((x <<< s) ||| (y >>> t)) + 2 ^ 64 * uint.Z (x >>> t) =
      2 ^ s.toNat * uint.Z x + uint.Z (y >>> t) := by
  rw [shift_join _ _ _ _ h, show (2 : Int) ^ 64 = 2 ^ s.toNat * 2 ^ t.toNat by rw [← Int.pow_add, h]]
  have := shift_split x t
  grind

theorem shift_right_step (x y s t : w64) (h : s.toNat + t.toNat = 64) :
    uint.Z x % 2 ^ s.toNat + 2 ^ s.toNat * uint.Z ((x >>> s) ||| (y <<< t)) =
      uint.Z x + 2 ^ 64 * (uint.Z y % 2 ^ s.toNat) := by
  rw [BitVec.or_comm, shift_join _ _ _ _ (by omega),
    show (2 : Int) ^ 64 = 2 ^ s.toNat * 2 ^ t.toNat by rw [← Int.pow_add, h]]
  have := shift_split x s
  grind

end Perennial.math.bits
