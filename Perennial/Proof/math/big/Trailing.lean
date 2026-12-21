/-
Trailing zero counts of a multiword magnitude.
-/
module

public import Perennial.Proof.math.big.Base
public import Perennial.Proof.math.bits.LowBit

@[expose] public section

namespace Perennial.math.big

private theorem word_pow (k : Nat) (hk : k < 64) : (W64 (2 ^ k)).toNat = 2 ^ k := by
  show (2 ^ k : Int).toNat % 2 ^ 64 = 2 ^ k
  push_cast
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)

/-- Higher words cannot change the low set bit of a nonzero first word. -/
theorem trailing_nonzero (x : w64) (xs : List w64) (hx : x ≠ 0) :
    (natValue (x :: xs)).trailingZeros = (uint.Z x).trailingZeros ∧
    (uint.Z x).trailingZeros < 64 := by
  let n := natValue (x :: xs)
  have hn : (n.toNat : Int) = n := Int.toNat_of_nonneg (natValue_nonneg _)
  have hw : W64 n.toNat = x := by rw [hn]; unfold n; rw [natValue]; word
  have hx' : W64 x.toNat = x := by word
  obtain ⟨h1, hb1⟩ := math.bits.isolate_low n.toNat (by rw [hw]; exact hx)
  obtain ⟨h2, hb2⟩ := math.bits.isolate_low x.toNat (by rw [hx']; exact hx)
  rw [hw, hn] at h1
  rw [hn] at hb1
  rw [hx'] at h2
  have h := congrArg BitVec.toNat (h1.symm.trans h2)
  rw [word_pow _ hb1, word_pow _ hb2] at h
  exact ⟨(Nat.pow_right_inj (by decide : 1 < 2)).mp h, hb2⟩

theorem trailing_zero (xs : List w64) (h : natValue xs ≠ 0) :
    (natValue (W64 0 :: xs)).trailingZeros = (natValue xs).trailingZeros + 64 := by
  rw [natValue, show uint.Z (W64 0) = 0 from rfl, Int.zero_add, Int.mul_comm,
    ← Int.shiftLeft_eq, Int.trailingZeros_shiftLeft h]

end Perennial.math.big
