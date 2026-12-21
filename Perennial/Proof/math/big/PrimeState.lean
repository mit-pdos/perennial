/- Shared facts for the probable-prime tests. -/
module

public import Perennial.Proof.math.big.TonelliState

@[expose] public section

namespace Perennial.math.big

theorem compare_equal {a b : Int} : W64 (a-b).sign = W64 0 ↔ a = b := by
  constructor
  · intro h
    by_cases lo : a < b
    · rw [Int.sign_eq_neg_one_of_neg (by omega)] at h; contradiction
    by_cases hi : b < a
    · rw [Int.sign_eq_one_of_pos (by omega)] at h; contradiction
    omega
  intro h; rw [h,Int.sub_self,Int.sign_zero]

end Perennial.math.big
