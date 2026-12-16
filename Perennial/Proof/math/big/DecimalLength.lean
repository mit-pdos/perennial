/- Buffer sizing for decimal formatting, using an upper bound on Log2(10). -/
module

public import Perennial.Proof.math.big.BinaryLength
public import Perennial.Proof.math.Results

@[expose] public section

namespace Perennial.math.big

open ieee754

/-- Check that the decimal digit count derived from an upper bound on
log₂(10) suffices even at the largest bit length giving this count. -/
private def decimalCheck : Nat → Bool
  | 0 => true
  | i+1 => decide (2^(((i+1)*33219281-1)/10000000) ≤ (10:Nat)^(i+1)) && decimalCheck i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem decimalCheck_all : decimalCheck 752 = true := by decide +kernel

private theorem decimalCheck_sound {n : Nat} (ok : decimalCheck n = true)
    (i : Nat) (le : i ≤ n) : 2^((i*33219281-1)/10000000) ≤ (10:Nat)^i := by
  induction n with
  | zero => rw [show i = 0 by omega]; decide
  | succ n ih =>
    simp only [decimalCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases eq : i = n+1
    · rw [eq]; exact ok.1
    exact ih ok.2 (by omega)

theorem decimal_digits {n : Nat} (size : n ≤ 2496) :
    2^n ≤ (10:Nat)^(n*10000000/33219281+1) := by
  apply Nat.le_trans _ (decimalCheck_sound decimalCheck_all _ (by omega))
  exact Nat.pow_le_pow_right (by decide) (by omega)

def decimalLog (log : w64) : Prop :=
  ∃ d : _root_.Rat, binary64.decode log = .finite false d ∧ 1 ≤ d ∧ d * 10000000 ≤ 33219281

theorem decimal_room {x : Nat} {n log : w64} (h : decimalLog log)
    (size : x.log2+1 ≤ 2496) (bits : sint.Z n = (x.log2 : Int)+1) :
    outputRoom x (W64 10) n log := by
  intro q enc
  obtain ⟨d,hd,lo,hi⟩ := h
  let m := x.log2+1
  let k := m*10000000/33219281
  have small : m ≤ 2^53 := by unfold m; omega
  have kn : k ≤ m := by unfold k; omega
  have dx := decode_int64ToFloat64 (v := n) (by word)
  rw [show n.toInt = (m : Int) by unfold m; word,Int.natAbs_natCast,
    decide_eq_false (show ¬(m:Int) < 0 by omega)] at dx
  have dp : 0 < d := by
    apply Rat.lt_of_le_of_ne (Rat.le_trans (by decide) lo)
    rintro rfl; exact absurd lo (by decide)
  have lower : (k: _root_.Rat) ≤ (m: _root_.Rat) / d := by
    apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)]
    apply Rat.le_of_mul_le_mul_right _ (show (0: _root_.Rat) < 10000000 by decide)
    rw [Rat.mul_assoc]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hi Rat.natCast_nonneg)
    exact_mod_cast (show k*33219281 ≤ m*10000000 by unfold k; omega)
  have upper : (m: _root_.Rat) / d ≤ m := by
    apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)]
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left lo (Rat.natCast_nonneg (a := m))
  obtain ⟨r,hr,rep,l,u⟩ := round_between false
    (rep_natCast_le (Nat.le_trans kn small)) (rep_natCast_le small) lower upper
  unfold float64Div at enc
  rw [Format.div_unseal] at enc
  unfold Format.divDef at enc
  rw [dx,hd] at enc
  simp only [Rat.ne_of_gt dp,↓reduceIte,Bool.false_xor,hr] at enc
  have decode := binary64.decode_of_encodes_rep rep enc
  have kl : (k:Int) ≤ r.floor := Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact l)
  have ku : (r.floor: _root_.Rat) ≤ ((m:Int): _root_.Rat) := by
    rw [Rat.intCast_natCast]; exact Rat.le_trans (Rat.floor_le _) u
  have le : r.floor ≤ (m:Int) := by exact_mod_cast ku
  refine ⟨r.floor,float64Trunc_of_decode decode,by omega,by omega,?_⟩
  change x < 10^(r.floor.toNat+1)
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.le_trans (decimal_digits size) (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (by
      change k ≤ r.floor.toNat; omega))))

set_option maxHeartbeats 1200000 in
theorem decimal_log_result {prod log : w64}
    (mul : float64Encodes (float64Mul (W64 13825510489450817230) (W64 4609176140021203710)) prod)
    (add : float64Encodes (float64Add prod (int64ToFloat64 (W64 4))) log) :
    decimalLog log := by
  have m : @Eq (Option w64) (binary64.encode (float64Mul (W64 13825510489450817230) (W64 4609176140021203710)))
      (some (W64 13827654785158443579)) := by
    unfold float64Mul; rw [Format.mul_unseal]
    exact @of_decide_eq_true _ ((inferInstance : DecidableEq (Option w64)) _ _) (by decide +kernel)
  unfold float64Encodes Format.encodes at mul add
  rw [m] at mul
  change prod = W64 13827654785158443579 at mul
  subst prod
  have a : @Eq (Option w64) (binary64.encode (float64Add (W64 13827654785158443579) (int64ToFloat64 (W64 4))))
      (some (W64 4614662735865160561)) := by
    unfold float64Add; rw [Format.add_unseal]
    exact @of_decide_eq_true _ ((inferInstance : DecidableEq (Option w64)) _ _) (by decide +kernel)
  rw [a] at add
  change log = W64 4614662735865160561 at add
  subst log
  exact ⟨7480317065143153 / 2251799813685248, by decide +kernel⟩

/-- The decimal estimate follows from the ordinary Log2 postcondition. -/
theorem decimal_log {y : w64} (h : log2Result (int64ToFloat64 (W64 10)) y) :
    decimalLog y := by
  specialize h (by unfold normal64; decide +kernel)
  rw [ite_eq_right (by decide +kernel),
    show logFraction (int64ToFloat64 (W64 10)) = W64 0x3fe4000000000000 by decide +kernel,
    show logExponent (int64ToFloat64 (W64 10)) = W64 4 by decide +kernel,
    portableLog_fiveEighths] at h
  obtain ⟨_, mul, add⟩ := h logDomain_fiveEighths
  exact decimal_log_result mul add

end Perennial.math.big
