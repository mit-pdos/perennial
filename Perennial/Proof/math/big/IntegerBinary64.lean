/- Binary64 conversion as a function of the mathematical integer. -/
module

public import Perennial.Proof.math.big.Binary64
public import Perennial.Proof.math.big.ExactBinary64

@[expose] public section

namespace Perennial.math.big

open ieee754

/-- The leading 64 bits and the two tests for discarded bits. Used when
the magnitude has at least 54 bits. The rounding bit is the 54th from
the top, and the sticky bit records any lower nonzero bit. -/
def integerBits (x : Nat) : RoundingBits :=
  let n := x.log2+1
  let k := n-54
  ⟨W64 ((x:Int)*2^64/2^n), W64 (bitAt x k), if (x:Int) % 2^k = 0 then W64 0 else W64 1⟩

theorem IntegerMantissa.rounding {x : Nat} {ws : List w64}
    (h : IntegerMantissa x ws) (big : 54 ≤ x.log2+1) :
    roundingBits ws = integerBits x := by
  let n := x.log2+1
  let p := 64*ws.length-n
  have width : n ≤ 64*ws.length := h.width
  have len := h.length_pos
  have pos : (0:Int) < 2^p := Int.pow_pos (by decide)
  have he : natValue ws = 2^p * (x:Int) := by rw [h.value,Int.mul_comm]
  have shift : (2:Int)^(64*ws.length-54) = 2^p * 2^(n-54) := by
    rw [← Int.pow_add]; unfold p n; congr 1; omega
  have high : wordAt ws (ws.length-1) = W64 ((x:Int)*2^64/2^n) := by
    have base := radix_pos (ws.length-1)
    obtain ⟨lo,hi⟩ := top_bounds ws len
    rw [Int.mul_comm] at lo hi
    have l := (Int.le_ediv_iff_mul_le base).mpr lo
    have u := (Int.ediv_lt_iff_lt_mul base).mpr hi
    have eq : natValue ws / radix (ws.length-1) = uint.Z (wordAt ws (ws.length-1)) := by omega
    have num : 2^n * natValue ws = radix (ws.length-1) * ((x:Int)*2^64) := by
      rw [he,← Int.mul_assoc,← Int.pow_add,show n+p = 64*ws.length from Nat.add_sub_of_le width,
        Int.mul_comm (x:Int),← Int.mul_assoc,← radix_succ,Nat.sub_add_cancel len,radix,Int.pow_mul]
    rw [← Int.mul_ediv_mul_of_pos _ _ base,← num,Int.mul_comm _ ((2:Int)^n),
      Int.mul_ediv_mul_of_pos _ _ (Int.pow_pos (by decide)),eq]
    word
  have zero : natValue ws % 2^(64*ws.length-54) = 0 ↔ (x:Int) % 2^(n-54) = 0 := by
    rw [he,shift,Int.mul_emod_mul_of_pos _ _ pos,Int.mul_eq_zero,or_iff_right (Int.ne_of_gt pos)]
  unfold roundingBits integerBits
  dsimp only
  simp only [zero]
  rw [high,bitAt,he,shift,Int.mul_ediv_mul_of_pos _ _ pos]
  rfl

/-- The integers handled by the direct conversion of the low word. -/
def directBinary64 (m : Nat) : Prop :=
  m.log2 < 63 ∧ m.log2+1 ≤ (m : Int).trailingZeros+53

instance (m : Nat) : Decidable (directBinary64 m) := by unfold directBinary64; infer_instance

/-- Exact signed binary64 decoding on the short path. Otherwise round the
leading 53 bits to nearest, breaking ties toward even, and report direction. -/
def integerFloat64 (x : Int) (f : w64) (acc : w8) : Prop :=
  if directBinary64 x.natAbs then
    binary64.decode f = .finite (decide (x < 0)) (x.natAbs : _root_.Rat) ∧ acc = W8 0
  else (f,acc) = packedFloat (integerBits x.natAbs) (x.natAbs.log2+1) (decide (x < 0))

end Perennial.math.big
