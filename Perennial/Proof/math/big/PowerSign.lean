/- Sign and modulus correction in Go's signed exponentiation. -/
module

public import Perennial.Proof.math.big.MagnitudePower

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- Go tests the sign of the original base even when it has replaced
the magnitude by the modular inverse for a negative exponent. -/
def powerResult (x y n r : Int) : Prop :=
  if y < 0 then
    if n = 0 then r = 1 else
    ∃ b : Int, 0 ≤ b ∧ b < n.natAbs ∧ x*b % n.natAbs = 1 % (n.natAbs : Int) ∧
      r = (if x < 0 then -b else b)^y.natAbs % n.natAbs
  else r = x^y.toNat % n.natAbs

def powerBase (x y n b : Int) : Prop :=
  if y < 0 then n ≠ 0 ∧ 0 ≤ b ∧ b < n.natAbs ∧ x*b % n.natAbs = 1 % (n.natAbs : Int)
  else b = x.natAbs

def powerNegative (x y r : Int) : Prop := 0 < r ∧ x < 0 ∧ y.natAbs % 2 = 1

instance (x y r : Int) : Decidable (powerNegative x y r) := by unfold powerNegative; infer_instance

theorem power_signed {x y n b r : Int}
    (base : powerBase x y n b) (eq : r = b^y.natAbs % n.natAbs) (hr : 0 ≤ r) :
    powerResult x y n ((if powerNegative x y r then -r else r) % n.natAbs) := by
  have hs : (if powerNegative x y r then -r else r) % n.natAbs =
      (if x < 0 then -b else b)^y.natAbs % n.natAbs := by
    have pos : r % n.natAbs = r := by rw [eq, Int.emod_emod]
    have neg : -r % n.natAbs = -(b^y.natAbs) % n.natAbs := by
      rw [eq]; simp only [Int.neg_emod, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
    unfold powerNegative
    by_cases hx : x < 0
    · rw [ite_eq_left hx, Int.neg_pow]
      by_cases odd : y.natAbs % 2 = 1
      · rw (occs := .pos [2]) [odd]; rw [Int.pow_one, Int.neg_one_mul, ← neg]
        split
        · rfl
        rw [show r = 0 by omega, Int.neg_zero]
      rw [ite_eq_right (by omega), show y.natAbs % 2 = 0 by omega, Int.pow_zero, Int.one_mul]
      exact pos.trans eq
    rw [ite_eq_right hx, ite_eq_right (by omega)]
    exact pos.trans eq
  unfold powerResult powerBase at *
  rw [hs]
  split
  · rename_i hy
    rw [ite_eq_left hy] at base
    rw [ite_eq_right base.1]
    exact ⟨b,base.2.1,base.2.2.1,base.2.2.2,rfl⟩
  rename_i hy
  rw [ite_eq_right hy] at base
  rw [show (if x < 0 then -b else b) = x by split <;> omega,
    show y.natAbs = y.toNat by omega]

theorem power_magnitude {x : Int} {a : Bool} {xs : List w64}
    (h : x = if a then -natValue xs else natValue xs) :
    natValue xs = (x.natAbs : Int) := by
  have := natValue_nonneg xs
  split at h <;> omega

end Perennial.math.big
