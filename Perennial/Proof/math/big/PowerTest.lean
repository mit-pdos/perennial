/- The low-bit test used to dispatch modular exponentiation. -/
module

public import Perennial.Proof.math.big.Trailing

@[expose] public section

namespace Perennial.math.big

theorem word_power_test (x : w64) (hx : x ≠ W64 0) :
    x &&& (x - W64 1) = W64 0 ↔ uint.Z x = 2^(uint.Z x).trailingZeros := by
  have hn : ~~~(x - W64 1) = -x := by
    have := BitVec.neg_eq_not_add (x - W64 1)
    word
  have h : x &&& (x - W64 1) = W64 0 ↔ x &&& -x = x := by
    rw [← hn]
    constructor <;> intro he <;> ext i
    all_goals
      have hv := congrArg (fun w : w64 => w.getLsbD i) he
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not] at hv ⊢
      grind
  have hw : W64 x.toNat = x := by word
  obtain ⟨hi, hb⟩ := math.bits.isolate_low x.toNat (by rw [hw]; exact hx)
  rw [hw] at hi
  rw [h, hi]
  have hl := Int.pow_lt_pow_of_lt (a := 2) (by decide) hb
  have hz : 0 ≤ (2 : Int)^(uint.Z x).trailingZeros := Int.pow_nonneg (by decide)
  change (2 : Int)^(uint.Z x).trailingZeros < 2^64 at hl
  change W64 (2^(uint.Z x).trailingZeros) = x ↔ _
  word

theorem magnitude_power_test (ws : List w64) (j : Nat) (v : w64)
    (hn : natNormalized ws) (hj : j < ws.length) (hv : v ≠ W64 0)
    (hd : ws.drop j = v :: ws.drop (j+1))
    (he : natValue ws = 2^(j*64) * natValue (ws.drop j))
    (ht : (natValue ws).trailingZeros = j*64 + (natValue (ws.drop j)).trailingZeros) :
    (natValue ws = 2^(natValue ws).trailingZeros ↔
      j = ws.length - 1 ∧ v &&& (v - W64 1) = W64 0) := by
  obtain ⟨ht', hb⟩ := trailing_nonzero v (ws.drop (j+1)) hv
  rw [hd, ht'] at ht
  rw [hd] at he
  rw [ht, Int.pow_add, he, word_power_test v hv, natValue]
  have hp : 0 < (2 : Int)^(j*64) := Int.pow_pos (by decide)
  have hl := Int.pow_lt_pow_of_lt (a := 2) (by decide) hb
  have hn' : natNormalized (ws.drop (j+1)) := by
    rw [natNormalized, List.getLast?_drop]; split
    · simp
    exact hn
  by_cases hz : j = ws.length - 1
  · rw [List.drop_eq_nil_of_le (show ws.length ≤ j+1 by omega), natValue,
      Int.mul_zero, Int.add_zero]
    exact ⟨fun h => ⟨hz, Int.eq_of_mul_eq_mul_left (by omega) h⟩, fun h => congrArg ((2 : Int)^(j*64) * ·) h.2⟩
  have hpos := natValue_pos _ (show ws.drop (j+1) ≠ [] by
    intro h
    have := congrArg List.length h
    simp only [List.length_drop, List.length_nil] at this
    omega) hn'
  constructor
  · intro h
    have := Int.eq_of_mul_eq_mul_left (by omega : (2 : Int)^(j*64) ≠ 0) h
    have : 0 ≤ uint.Z v := by word
    omega
  exact fun h => absurd h.1 hz

end Perennial.math.big
