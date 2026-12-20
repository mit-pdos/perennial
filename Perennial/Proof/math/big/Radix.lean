/- Text encodings in bases 2 through 62, using the math/big digit order. -/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

def radixDigit (n : Nat) : w8 :=
  (go!"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")[n]?.getD (W8 0)

/-- Canonical most-significant-digit-first representation, including one digit for zero. -/
def radixMagnitude (base n : Nat) : List w8 :=
  if _h : 1 < base ∧ base ≤ n then
    radixMagnitude base (n / base) ++ [radixDigit (n % base)]
  else [radixDigit n]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) _h.1

def radixText (base : Nat) (x : Int) : List w8 :=
  (if x < 0 then go!"-" else []) ++ radixMagnitude base x.natAbs

theorem radixText_zero (base : Nat) : radixText base 0 = go!"0" := by
  rw [radixText,radixMagnitude,dite_eq_right (by simp; omega)]
  rfl

theorem radixText_nonempty (base : Nat) (x : Int) : radixText base x ≠ [] := by
  rw [radixText,radixMagnitude]
  repeat' split
  all_goals simp

end Perennial.math.big
