/-
The most significant bit in Go's carry and borrow formulas.
-/
module

public import Perennial.Proof.math.bits.Base

@[expose] public section

namespace Perennial.math.bits

private theorem top (x : w64) :
    uint.Z (x >>> W64 63) = if x.msb then 1 else 0 := by
  change ((x >>> (63 : Nat)).toNat : Int) = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.msb_eq_decide]
  have := x.isLt
  split <;> simp_all only [decide_eq_true_eq] <;> omega

theorem carry_exact (x y c : w64) (hc : uint.Z c ≤ 1) :
    let r := x + y + c
    let f := ((x &&& y) ||| ((x ||| y) &&& ~~~r)) >>> W64 63
    uint.Z f ≤ 1 ∧ uint.Z r + 2 ^ 64 * uint.Z f = uint.Z x + uint.Z y + uint.Z c := by
  dsimp only
  rw [top]
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not]
  simp only [BitVec.msb_eq_decide]
  unfold uint.Z at *
  simp only [BitVec.toNat_add] at *
  split <;> simp_all <;> omega

theorem borrow_exact (x y c : w64) (hc : uint.Z c ≤ 1) :
    let r := x - y - c
    let f := ((~~~x &&& y) ||| (~~~(x ^^^ y) &&& r)) >>> W64 63
    uint.Z f ≤ 1 ∧ uint.Z r - 2 ^ 64 * uint.Z f = uint.Z x - uint.Z y - uint.Z c := by
  dsimp only
  rw [top]
  simp only [BitVec.msb_or, BitVec.msb_and, BitVec.msb_not, BitVec.msb_xor]
  simp only [BitVec.msb_eq_decide]
  unfold uint.Z at *
  simp only [BitVec.toNat_sub] at *
  split <;> simp_all <;> omega

end Perennial.math.bits
