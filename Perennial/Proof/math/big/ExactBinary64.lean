/- Exact binary64 conversions on Int.Float64's single-word path. -/
module

public import Perennial.Golang.Theory.FloatRound
public import Perennial.Proof.math.big.Trailing

@[expose] public section

namespace Perennial.math.big

open ieee754 ieee754.binary64

theorem trailing_bound (m : Nat) (pos : 0 < m) :
    (m : Int).trailingZeros ≤ m.log2 := by
  have h := Int.le_of_dvd (show 0 < (m : Int) by omega)
    (Int.two_pow_trailingZeros_dvd (show (m:Int) ≠ 0 by omega))
  have he : 2^(m:Int).trailingZeros ≤ m := by exact_mod_cast h
  have lt := Nat.lt_log2_self (n := m)
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (Nat.lt_of_le_of_lt he lt))

theorem exact_integer_rep (m : Nat) (pos : 0 < m) (small : m.log2 < 63)
    (digits : m.log2+1 ≤ (m:Int).trailingZeros+53) : binary64.Rep (m : _root_.Rat) := by
  let t := (m:Int).trailingZeros
  have ht : t ≤ m.log2 := trailing_bound m pos
  have dvd : 2^t ∣ m := by
    have h := Int.two_pow_trailingZeros_dvd (show (m:Int) ≠ 0 by omega)
    exact_mod_cast h
  obtain ⟨q,hq⟩ := dvd
  have lt := Nat.lt_log2_self (n := m)
  have h : q < 2^53 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^t)
    rw [← hq,← Nat.pow_add]
    exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) digits)
  refine ⟨q,t,h,by omega,by omega,?_⟩
  rw [pow2_natCast,hq,Nat.mul_comm]
  norm_cast

theorem decode_uint64_exact (w : w64) (h : binary64.Rep (w.toNat : _root_.Rat)) :
    binary64.decode (uint64ToFloat64 w) = .finite false (w.toNat : _root_.Rat) := by
  have nn : ¬(w.toNat : _root_.Rat) < 0 := by exact_mod_cast Nat.not_lt_zero _
  have eq : binary64.ofConst (w.toNat : _root_.Rat) = .finite false (w.toNat : _root_.Rat) := by
    rw [Format.ofConst_unseal,Format.ofConstDef,Format.roundRat,decide_eq_false nn,
      ite_eq_right nn,round_rep _ h,ite_eq_right (by simp)]
  obtain ⟨b,he,hd⟩ := encode_rep false h
  unfold uint64ToFloat64 ratToFloat64
  rw [eq,he]; exact hd

end Perennial.math.big
