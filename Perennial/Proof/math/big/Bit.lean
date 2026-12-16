/-
Bit indexing of signed integers and little-endian magnitudes.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

/-- Euclidean division gives the infinite two's-complement representation,
including the sign extension above the most significant word. -/
def bitAt (x : Int) (i : Nat) : Int := x / 2 ^ i % 2

theorem bitAt_neg (x : Int) (hx : 0 < x) (i : Nat) :
    bitAt (-x) i = 1 - bitAt (x - 1) i := by
  have h := Int.negSucc_ediv (x - 1).toNat (show (0 : Int) < 2 ^ i from Int.pow_pos (by decide))
  rw [show Int.negSucc (x - 1).toNat = -x by omega, Int.toNat_of_nonneg (by omega)] at h
  unfold bitAt
  change -x / 2 ^ i = -((x - 1) / 2 ^ i + 1) at h
  rw [h]
  omega

theorem bitAt_nat (x i : Nat) : bitAt x i = ((x.testBit i).toNat : Int) := by
  rw [Nat.toNat_testBit]
  unfold bitAt
  norm_cast

theorem bitAt_low (w : w64) (ws : List w64) (i : Nat) (hi : i < 64) :
    bitAt (natValue (w :: ws)) i = bitAt (uint.Z w) i := by
  let x := natValue (w :: ws)
  have hn : (x.toNat : Int) = x := Int.toNat_of_nonneg (natValue_nonneg _)
  have hw : x.toNat % 2 ^ 64 = w.toNat := by
    have he : W64 x.toNat = w := by rw [hn]; unfold x; rw [natValue]; word
    exact congrArg BitVec.toNat he
  change bitAt x i = bitAt (w.toNat : Int) i
  rw [← hn, bitAt_nat, bitAt_nat, ← hw, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

theorem bitAt_high (w : w64) (ws : List w64) (i : Nat) :
    bitAt (natValue (w :: ws)) (64 + i) = bitAt (natValue ws) i := by
  have hw : uint.Z w / 2 ^ 64 = 0 := by word
  unfold bitAt
  rw [natValue, Int.pow_add, ← Int.ediv_ediv_of_nonneg (by decide),
    Int.add_mul_ediv_left _ _ (by decide), hw, Int.zero_add]

theorem bitAt_word (ws : List w64) (j k : Nat) (hk : k < 64) :
    bitAt (natValue ws) (64 * j + k) = bitAt (uint.Z (ws[j]?.getD (W64 0))) k := by
  induction j generalizing ws with
  | zero =>
    cases ws with
    | nil => simp [bitAt, natValue, uint.Z]
    | cons w ws => simpa using bitAt_low w ws k hk
  | succ j ih =>
    cases ws with
    | nil => simp [bitAt, natValue, uint.Z]
    | cons w ws =>
      rw [show 64 * (j + 1) + k = 64 + (64 * j + k) by omega, bitAt_high, ih]
      rfl

theorem word_bit (w k : w64) :
    (w >>> k) &&& W64 1 = W64 (bitAt (uint.Z w) k.toNat) := by
  change _ = W64 (bitAt (w.toNat : Int) k.toNat)
  rw [bitAt_nat, Nat.toNat_testBit]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
    show (W64 1).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  word

end Perennial.math.big
