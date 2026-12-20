/- Truncation at a word boundary or inside the last retained word. -/
module

public import Perennial.Proof.math.big.Carry

@[expose] public section

namespace Perennial.math.big

theorem take_mod (xs : List w64) (k : Nat) (hk : k ≤ xs.length) :
    natValue (xs.take k) = natValue xs % radix k := by
  have h := natValue_append (xs.take k) (xs.drop k)
  have hl := natValue_lt_radix (xs.take k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at h
  rw [List.length_take, Nat.min_eq_left hk] at hl
  rw [h, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (natValue_nonneg _) hl]

theorem mask_word (x s : w64) (hs : s.toNat < 64) :
    uint.Z (x &&& ((W64 1 <<< s) - W64 1)) = uint.Z x % 2^s.toNat := by
  have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) hs
  have he : (W64 1 <<< s).toNat = 2^s.toNat := by
    change ((W64 1) <<< s.toNat).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (W64 1).toNat = 1 from rfl,
      Nat.one_mul, Nat.mod_eq_of_lt hp]
  have hm : ((W64 1 <<< s) - W64 1).toNat = 2^s.toNat - 1 := by
    have hpos : 0 < 2^s.toNat := Nat.pow_pos (by decide)
    word
  simp only [uint.Z, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod,
    Int.natCast_pow]
  rfl

theorem partial_mod (xs : List w64) (k : Nat) (s : w64) (h : k < xs.length) (hs : s.toNat < 64) :
    natValue xs % 2^(64*k + s.toNat) =
      natValue (xs.take k) + radix k * (uint.Z xs[k] % 2^s.toNat) := by
  symm
  rw [Int.pow_add, Int.pow_mul]
  change _ = natValue xs % (radix k * 2 ^ s.toNat)
  have hd : radix k * 2 ^ s.toNat ∣ radix (k+1) := by
    refine ⟨2^(64 - s.toNat), ?_⟩
    rw [radix_succ, Int.mul_assoc, ← Int.pow_add, Nat.add_sub_of_le (by omega)]
  rw [← Int.emod_emod_of_dvd (natValue xs) hd, ← take_mod xs _ h,
    natValue_take_step _ _ _ (List.getElem?_eq_getElem h)]
  have hp : 0 < (2 : Int)^s.toNat := Int.pow_pos (by decide)
  have hr : 0 < radix k := Int.pow_pos (by decide)
  have hx := natValue_lt_radix (xs.take k)
  rw [List.length_take, Nat.min_eq_left (by omega)] at hx
  have hb := Int.mul_le_mul_of_nonneg_left
    (show uint.Z xs[k] % 2^s.toNat + 1 ≤ 2^s.toNat from Int.emod_lt_of_pos _ hp)
    (Int.le_of_lt hr)
  rw [Int.mul_add, Int.mul_one] at hb
  have h0 := Int.mul_nonneg (Int.le_of_lt hr) (Int.emod_nonneg (uint.Z xs[k]) (Int.ne_of_gt hp))
  have h1 := natValue_nonneg (xs.take k)
  have hm := Int.emod_add_mul_ediv (uint.Z xs[k]) (2^s.toNat)
  have eq : natValue (xs.take k) + radix k * uint.Z xs[k] =
      natValue (xs.take k) + radix k * (uint.Z xs[k] % 2^s.toNat) +
        radix k * 2^s.toNat * (uint.Z xs[k] / 2^s.toNat) := by grind
  rw [eq, Int.add_mul_emod_self_left]
  symm
  apply Int.emod_eq_of_lt <;> omega

theorem mask_mod (xs : List w64) (k : Nat) (s : w64) (h : k < xs.length) (hs : s.toNat < 64) :
    natValue ((xs.take (k+1)).set k (xs[k] &&& ((W64 1 <<< s) - W64 1))) =
      natValue xs % 2^(64*k + s.toNat) := by
  have hl : (xs.take (k+1)).length = k+1 := by rw [List.length_take, Nat.min_eq_left h]
  have he := natValue_store_step (xs.take (k+1)) k (xs[k] &&& ((W64 1 <<< s) - W64 1)) (by omega)
  rw [List.take_of_length_le (by rw [List.length_set, hl]; omega), List.take_take,
    Nat.min_eq_left (by omega), mask_word _ _ hs] at he
  rw [he, partial_mod xs k s h hs]

theorem shift_low_zero (w s : w64) (hs : s.toNat < 64) :
    w <<< (W64 64 - s) = W64 0 ↔ uint.Z w % 2^s.toNat = 0 := by
  have h : 2^64 = 2^s.toNat * 2^(64-s.toNat) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  rw [← BitVec.toNat_inj,BitVec.shiftLeft_eq',BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    show (W64 64-s).toNat = 64-s.toNat by word,h,Nat.mul_mod_mul_right]
  have ne := Nat.ne_of_gt (Nat.two_pow_pos (64-s.toNat))
  rw [show (W64 0).toNat = 0 by decide,Nat.mul_eq_zero,or_iff_left ne]
  unfold uint.Z; rw [← show ((2^s.toNat : Nat) : Int) = 2^s.toNat by simp,← Int.natCast_emod]; omega

theorem sticky_zero (xs : List w64) (k : Nat) (s : w64) (h : k < xs.length) (hs : s.toNat < 64) :
    natValue xs % 2^(64*k + s.toNat) = 0 ↔
      natValue (xs.take k) = 0 ∧ xs[k] <<< (W64 64 - s) = W64 0 := by
  rw [partial_mod xs k s h hs,shift_low_zero _ _ hs]
  have hr : 0 < radix k := Int.pow_pos (by decide)
  have h0 := natValue_nonneg (xs.take k)
  have h1 := Int.emod_nonneg (uint.Z xs[k]) (Int.ne_of_gt (show 0 < (2:Int)^s.toNat from Int.pow_pos (by decide)))
  have h2 := Int.mul_nonneg (Int.le_of_lt hr) h1
  constructor
  · intro e
    exact ⟨by omega,(Int.mul_eq_zero.mp (by omega)).resolve_left (Int.ne_of_gt hr)⟩
  rintro ⟨a,b⟩
  rw [a,b,Int.mul_zero,Int.zero_add]

end Perennial.math.big
