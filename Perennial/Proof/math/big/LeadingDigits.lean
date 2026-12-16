/- Leading digits used by lehmerSimulate, including implicit high zeros. -/
module

public import Perennial.Proof.math.big.Lehmer
public import Perennial.Proof.math.big.Quotient

@[expose] public section

namespace Perennial.math.big

def leadingDigit (xs : List w64) (k : Nat) (s : w64) : w64 :=
  wordAt xs (k+1) <<< s ||| wordAt xs k >>> (W64 64 - s)

private theorem scaled_at (ws : List w64) (i : Nat) :
    natValue (ws.drop i) * radix i ≤ natValue ws ∧ natValue ws < natValue (ws.drop i) * radix i + radix i := by
  have h := suffix_bounds ws 0 i
  simp only [List.drop_zero, Nat.zero_add, Int.mul_add, Int.mul_one] at h
  rw [Int.mul_comm (natValue (ws.drop i))]
  exact h

theorem leading_bounds (ws : List w64) (k : Nat) (s : w64)
    (hl : ws.length ≤ k+2) (hs : uint.Z s < 64)
    (hi : uint.Z (wordAt ws (k+1)) * 2^s.toNat < 2^64) :
    let D := radix k * 2^(W64 64 - s).toNat
    let v := uint.Z (leadingDigit ws k s)
    v * D ≤ natValue ws ∧ natValue ws < v * D + D := by
  let t := W64 64 - s
  let a := wordAt ws (k+1)
  let b := wordAt ws k
  have ht : s.toNat + t.toNat = 64 := by unfold t; word
  have pp : 0 < (2 : Int)^s.toNat := Int.pow_pos (by decide)
  have pt : 0 < (2 : Int)^t.toNat := Int.pow_pos (by decide)
  have fit : uint.Z a < 2^t.toNat := by
    apply Int.lt_of_not_ge
    intro h
    have h1 := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt pp)
    rw [← Int.pow_add, ht, Int.mul_comm] at h1
    exact Int.not_lt_of_ge h1 hi
  have hshift : uint.Z (b >>> t) = uint.Z b / 2^t.toNat := by
    unfold uint.Z
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Int.natCast_ediv, Int.natCast_pow]
    rfl
  have hv : uint.Z (leadingDigit ws k s) * 2^t.toNat =
      uint.Z a * 2^64 + uint.Z b / 2^t.toNat * 2^t.toNat := by
    rw [leadingDigit, math.bits.shift_join _ _ _ _ ht, Int.emod_eq_of_lt (by word) fit,
      hshift, Int.add_mul, Int.mul_comm _ (uint.Z a), Int.mul_assoc, ← Int.pow_add, ht]
  have hw : natValue (ws.drop k) = uint.Z a * 2^64 + uint.Z b := by
    rw [suffix_digit ws k, suffix_digit ws (k+1), List.drop_eq_nil_of_le (by omega), natValue]
    unfold a b; omega
  have h0 := Int.ediv_mul_le (uint.Z b) (Int.ne_of_gt pt)
  have h1 := Int.lt_mul_ediv_self_add (x := uint.Z b) pt
  rw [Int.mul_comm] at h1
  have lo := Int.mul_le_mul_of_nonneg_right
    (show uint.Z (leadingDigit ws k s) * 2^t.toNat ≤ natValue (ws.drop k) by omega)
    (Int.le_of_lt (radix_pos k))
  have up := Int.mul_le_mul_of_nonneg_right
    (show natValue (ws.drop k) + 1 ≤ uint.Z (leadingDigit ws k s) * 2^t.toNat + 2^t.toNat by omega)
    (Int.le_of_lt (radix_pos k))
  rw [Int.add_mul, Int.one_mul, Int.add_mul] at up
  have h := scaled_at ws k
  change uint.Z (leadingDigit ws k s) * (radix k * 2^t.toNat) ≤ natValue ws ∧
    natValue ws < uint.Z (leadingDigit ws k s) * (radix k * 2^t.toNat) + radix k * 2^t.toNat
  rw [Int.mul_comm (radix k), ← Int.mul_assoc]
  omega


theorem leading_order (xs ys : List w64) (i : Nat) (h : natValue ys ≤ natValue xs) :
    natValue (ys.drop i) ≤ natValue (xs.drop i) := by
  have hi := scaled_at xs i
  have lo := scaled_at ys i
  apply Int.le_of_not_gt
  intro hlt
  have := Int.mul_le_mul_of_nonneg_right (show natValue (xs.drop i) + 1 ≤ natValue (ys.drop i) by omega)
    (Int.le_of_lt (radix_pos i))
  rw [Int.add_mul, Int.one_mul] at this
  omega

theorem leading_pair (xs ys : List w64) (k : Nat) (s : w64)
    (hl : xs.length = k+2) (hl' : ys.length ≤ xs.length)
    (h : natValue ys ≤ natValue xs) (hs : uint.Z s < 64)
    (hi : uint.Z (wordAt xs (k+1)) * 2^s.toNat < 2^64) :
    LeadingPair (natValue xs) (natValue ys) (uint.Z (leadingDigit xs k s))
      (uint.Z (leadingDigit ys k s)) (radix k * 2^(W64 64 - s).toNat) ∧
    uint.Z (leadingDigit ys k s) ≤ uint.Z (leadingDigit xs k s) := by
  have ord := leading_order xs ys (k+1) h
  rw [suffix_digit ys (k+1), suffix_digit xs (k+1),
    List.drop_eq_nil_of_le (show ys.length ≤ k+1+1 by omega),
    List.drop_eq_nil_of_le (show xs.length ≤ k+1+1 by omega),
    natValue, Int.mul_zero, Int.add_zero, Int.add_zero] at ord
  have hy := Int.mul_le_mul_of_nonneg_right ord
    (Int.le_of_lt (show (0 : Int) < 2^s.toNat from Int.pow_pos (by decide)))
  obtain ⟨a0, a1⟩ := leading_bounds xs k s (by omega) hs hi
  obtain ⟨b0, b1⟩ := leading_bounds ys k s (by omega) hs (by omega)
  have hp : 0 < radix k * 2^(W64 64 - s).toNat := Int.mul_pos (radix_pos k) (Int.pow_pos (by decide))
  refine ⟨⟨hp, a0, a1, b0, b1⟩, ?_⟩
  apply Int.le_of_not_gt
  intro hlt
  have := Int.mul_le_mul_of_nonneg_right
    (show uint.Z (leadingDigit xs k s) + 1 ≤ uint.Z (leadingDigit ys k s) by omega) (Int.le_of_lt hp)
  rw [Int.add_mul, Int.one_mul] at this
  omega


end Perennial.math.big
