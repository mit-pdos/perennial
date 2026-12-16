/- The Jacobi symbol by quadratic reciprocity, including Go's sign convention
for a negative denominator. -/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

def oddPart (r : Int) := r >>> r.trailingZeros

theorem oddPart_bounds (r : Int) (hr : 0 < r) :
    0 < oddPart r ∧ oddPart r ≤ r ∧ oddPart r % 2 = 1 := by
  have odd := Int.shiftRight_trailingZeros_mod_two (show r ≠ 0 by omega)
  unfold oddPart
  refine ⟨?_,?_,odd⟩
  · rw [Int.shiftRight_eq_div_pow] at odd ⊢
    push_cast at odd ⊢
    have hp : 0 < (2 : Int)^r.trailingZeros := Int.pow_pos (by decide)
    have := Int.ediv_nonneg (Int.le_of_lt hr) (Int.le_of_lt hp)
    omega
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  exact Int.ediv_le_self _ (by omega)

def jacobiTwo (b : Int) (k : Nat) : Int :=
  if k % 2 = 1 ∧ (b % 8 = 3 ∨ b % 8 = 5) then -1 else 1

def reciprocity (b c : Int) : Int :=
  if b % 4 = 3 ∧ c % 4 = 3 then -1 else 1

/-- Jacobi symbol for positive odd denominators. -/
def jacobiPositive (a b : Int) : Int :=
  if b = 1 then 1 else
  if _hb : 0 < b then
    let r := a % b
    if _hr : r = 0 then 0 else
    jacobiTwo b r.trailingZeros * reciprocity b (oddPart r) * jacobiPositive b (oddPart r)
  else 0
termination_by b.toNat
decreasing_by
  have hi := Int.emod_lt_of_pos a _hb
  have lo := Int.emod_nonneg a (show b ≠ 0 by omega)
  have := oddPart_bounds (a%b) (by omega)
  omega

def jacobiSymbol (x y : Int) : Int :=
  (if y < 0 ∧ x < 0 then -1 else 1) * jacobiPositive x y.natAbs

theorem jacobi_reduction (a b j : Int) (hb : 1 < b) (hne : a % b ≠ 0) :
    j * jacobiPositive a b =
      j * jacobiTwo b (a%b).trailingZeros * reciprocity b (oddPart (a%b)) *
        jacobiPositive b (oddPart (a%b)) := by
  rw [jacobiPositive]
  simp only [show b ≠ 1 by omega, show 0 < b by omega, hne, ↓reduceDIte, ↓reduceIte, Int.mul_assoc]

theorem jacobi_multiple (a b : Int) (hb : 1 < b) (he : a % b = 0) :
    jacobiPositive a b = 0 := by
  rw [jacobiPositive]
  simp [show b ≠ 1 by omega, show 0 < b by omega, he]

end Perennial.math.big
