/-
The isolated low bit of a nonzero word gives the trailing zero count of
any natural number represented by that low word.
-/
module

public import Perennial.Proof.math.bits.Base

@[expose] public section

namespace Perennial.math.bits

private theorem twice (n : Nat) : W64 (↑(2 * n : Nat)) = W64 n <<< 1 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change _ = W64 n * W64 2
  word

private theorem odd (n : Nat) :
    (W64 (↑(2 * n + 1 : Nat)) &&& -W64 (↑(2 * n + 1 : Nat))) = 1#64 := by
  have hn : -W64 (↑(2 * n + 1 : Nat)) = ~~~(W64 (↑(2 * n : Nat))) := by
    rw [BitVec.not_eq_neg_add]
    word
  have ho : W64 (↑(2 * n + 1 : Nat)) = W64 (↑(2 * n : Nat)) ||| 1#64 := by
    unfold W64
    rw [BitVec.ofInt_natCast, BitVec.ofInt_natCast,
      Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) n, BitVec.ofNat_or]
  rw [hn, ho, twice, BitVec.and_or_distrib_right, BitVec.and_not_self, show (0 : w64) = 0#64 from rfl, BitVec.zero_or]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases h : i = 0 <;> simp [h]

theorem isolate_low (n : Nat) (hn : W64 n ≠ 0) :
    (W64 n &&& -W64 n) = W64 (2 ^ (n : Int).trailingZeros) ∧ (n : Int).trailingZeros < 64 := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact hn rfl)
  obtain ⟨k, hk | hk⟩ : ∃ k : Nat, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst n
    have hw : W64 k ≠ 0 := by
      intro h
      apply hn
      rw [twice, h]
      rfl
    obtain ⟨ih, hlt⟩ := isolate_low k hw
    have he : (↑(2 * k : Nat) : Int).trailingZeros = (k : Int).trailingZeros + 1 := by
      rw [Int.natCast_mul]
      exact Int.trailingZeros_two_mul (by omega)
    rw [he, twice, ← BitVec.shiftLeft_neg, ← BitVec.shiftLeft_and_distrib, ih]
    constructor
    · rw [Int.pow_succ, BitVec.shiftLeft_eq_mul_twoPow]
      unfold W64
      rw [BitVec.ofInt_mul]
      rfl
    · apply Nat.lt_of_not_le
      intro h
      have hd := Int.two_pow_trailingZeros_dvd (i := (↑(2 * k : Nat))) (by omega)
      rw [he, show (k : Int).trailingZeros + 1 = 64 by omega] at hd
      obtain ⟨t, ht⟩ := hd
      apply hn
      rw [ht]
      word
  · subst n
    rw [odd, Int.natCast_add, Int.natCast_mul]
    change _ ∧ (2 * (k : Int) + 1).trailingZeros < 64
    simp [Int.trailingZeros_two_mul_add_one]
termination_by n

end Perennial.math.bits
