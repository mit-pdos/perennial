/- Splitting an even modulus into coprime factors and reconstructing the residue. -/
module

public import Perennial.Proof.math.big.MagnitudeInverse
public import Perennial.Proof.math.big.PowerTest

@[expose] public section

namespace Perennial.math.big

theorem odd_coprime_pow (b : Int) (odd : b % 2 = 1) (n : Nat) :
    Int.gcd b (2^n) = 1 := by
  have h : Int.gcd b 2 = 1 := by rw [← gcd_mod, odd]; decide
  change Nat.Coprime b.natAbs (2^n : Int).natAbs
  rw [Int.natAbs_pow]
  exact Nat.Coprime.pow_right n h

theorem power_factors (m : Int) (hm : 0 < m) (even : m % 2 = 0)
    (notpow : m ≠ 2^m.trailingZeros) (n : Nat) (hn : n = m.trailingZeros) :
    0 < n ∧ m = 2^n * (m / 2^n) ∧ 1 < m / 2^n ∧ (m / 2^n) % 2 = 1 := by
  subst n
  have h : m ≠ 0 := by omega
  have odd := Int.shiftRight_trailingZeros_mod_two h
  rw [Int.shiftRight_eq_div_pow] at odd
  push_cast at odd
  have split := Int.mul_ediv_cancel' (Int.two_pow_trailingZeros_dvd h)
  have hp : 0 < (2 : Int)^m.trailingZeros := Int.pow_pos (by decide)
  have hq := Int.ediv_nonneg (Int.le_of_lt hm) (Int.le_of_lt hp)
  refine ⟨?_, split.symm, ?_, odd⟩
  · by_cases hz : m.trailingZeros = 0
    · rw [hz, Int.pow_zero, Int.ediv_one] at odd; omega
    omega
  have ne : m / 2^m.trailingZeros ≠ 1 := by
    intro he; rw [he, Int.mul_one] at split; exact notpow split.symm
  omega

theorem chinese_remainder (a b z inv : Int) (ha : 0 < a) (hb : 0 < b)
    (hi : b * inv % a = 1 % a) :
    z%b + (((z%a - z%b)%a * inv)%a) * b = z % (a*b) := by
  let r := z % (a*b)
  have hpos := Int.mul_pos ha hb
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hlt : r < a*b := Int.emod_lt_of_pos _ hpos
  have er : r % a = z % a := Int.emod_emod_of_dvd _ ⟨b, rfl⟩
  have es : r % b = z % b := Int.emod_emod_of_dvd _ ⟨a, Int.mul_comm a b⟩
  have hq : 0 ≤ r/b := Int.ediv_nonneg hr (Int.le_of_lt hb)
  have ht : r/b < a := (Int.ediv_lt_iff_lt_mul hb).mpr hlt
  have eq : r - r%b = r/b * b := by
    rw [Int.mul_comm]; have := Int.emod_add_mul_ediv r b; omega
  have he : ((z%a - z%b)%a * inv)%a = r/b := by
    rw [← er, ← es, Int.emod_sub_emod, eq, Int.mul_emod, Int.emod_emod,
      ← Int.mul_emod, Int.mul_assoc, Int.mul_emod, hi, ← Int.mul_emod, Int.mul_one,
      Int.emod_eq_of_lt hq ht]
  rw [he, ← es, ← eq]; change _ = r; omega

end Perennial.math.big
