/- Integer Newton iteration in nat.sqrt. -/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

def floorRoot (x : Int) : Int := x.toNat.sqrt

theorem floorRoot_bounds {x : Int} (hx : 0 ≤ x) :
    floorRoot x * floorRoot x ≤ x ∧ x < (floorRoot x + 1) * (floorRoot x + 1) := by
  have lo := Int.ofNat_le.mpr (Nat.sqrt_le x.toNat)
  have hi := Int.ofNat_lt.mpr (Nat.lt_succ_sqrt x.toNat)
  simp only [Int.natCast_mul, Int.natCast_succ, Int.toNat_of_nonneg hx] at lo hi
  exact ⟨lo, hi⟩

theorem floorRoot_pos {x : Int} (h : 0 < x) : 0 < floorRoot x := by
  have hi := (floorRoot_bounds (by omega : 0 ≤ x)).2
  have hn : 0 ≤ floorRoot x := Int.natCast_nonneg _
  apply Int.lt_of_not_ge
  intro he
  rw [show floorRoot x = 0 by omega] at hi
  omega

theorem floorRoot_small {x : Int} (hx : 0 ≤ x) (h : x ≤ 1) : floorRoot x = x := by
  have : x = 0 ∨ x = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem root_seed {x : Int} (b : w64)
    (hb : sint.Z b = (x.toNat.log2 : Int) + 1) :
    floorRoot x ≤ 2 ^ ((b + W64 1) / W64 2).toNat := by
  let k := ((b + W64 1) / W64 2).toNat
  have h : x.toNat.log2 + 1 ≤ k+k := by unfold k; word
  have hlt := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := x.toNat)) (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.pow_add] at hlt
  have hh : x.toNat.sqrt ≤ 2 ^ k := by
    apply Nat.le_of_not_gt
    intro he
    have le := Nat.mul_le_mul (Nat.le_of_lt he) (Nat.le_of_lt he)
    exact Nat.not_lt_of_le (Nat.le_trans le (Nat.sqrt_le _)) hlt
  simpa [floorRoot, k] using Int.ofNat_le.mpr hh

theorem root_step {x z : Int} (hx : 0 < x) (hz : floorRoot x ≤ z) :
    floorRoot x ≤ (x / z + z) / 2 := by
  have pos := floorRoot_pos hx
  have lo := (floorRoot_bounds (Int.le_of_lt hx)).1
  have hs := Int.sq_nonneg (floorRoot x - z)
  rw [Int.pow_succ, Int.pow_one, Int.sub_mul, Int.mul_sub, Int.mul_sub,
    Int.mul_comm z (floorRoot x)] at hs
  have le : floorRoot x * 2 - z ≤ x / z := by
    apply (Int.le_ediv_iff_mul_le (by omega)).mpr
    rw [Int.sub_mul, Int.mul_right_comm]
    omega
  apply (Int.le_ediv_iff_mul_le (by decide)).mpr
  omega

theorem root_stop {x z : Int} (hx : 0 < x) (hz : floorRoot x ≤ z)
    (h : z ≤ (x / z + z) / 2) : z = floorRoot x := by
  have pos := floorRoot_pos hx
  have le := (Int.le_ediv_iff_mul_le (by decide : (0 : Int) < 2)).mp h
  have bound : z * z ≤ x := (Int.le_ediv_iff_mul_le (by omega : 0 < z)).mp (by omega)
  have hi := (floorRoot_bounds (Int.le_of_lt hx)).2
  apply Int.le_antisymm _ hz
  apply Int.le_of_not_gt
  intro hlt
  have := Int.mul_self_le_mul_self (a := floorRoot x + 1) (b := z) (by omega) (by omega)
  omega

end Perennial.math.big
