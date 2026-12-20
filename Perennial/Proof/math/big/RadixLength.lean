/- Check the binary64 buffer estimate for each allowed radix and bit length. -/
module

public import Perennial.Proof.math.big.BinaryLength
public import Perennial.Proof.math.LogBounds

@[expose] public section

namespace Perennial.math.big
open ieee754

private def positiveNormal (x : w64) : Bool :=
  match binary64.decode x with
  | .finite false m => decide (pow2 (-1022) ≤ m)
  | _ => false

private theorem positiveNormal_sound {x} (h : positiveNormal x = true) : portableLogDomain x := by
  unfold positiveNormal at h
  split at h <;> simp_all [portableLogDomain]

/-- Compute only when both reductions are covered and both encodings unique. -/
private def checkedLog (x : w64) : Option w64 :=
  let f := logFraction x
  if positiveNormal x then
    if float64Eq f (W64 0x3fe0000000000000) then
      some (int64ToFloat64 (logExponent x - W64 1))
    else if positiveNormal f && !float64Eq (logFraction f) (W64 0x3fe6a09e667f3bcd) then
      (binary64.encode (float64Mul (portableLog f) (W64 4609176140021203710))).bind fun p =>
        binary64.encode (float64Add p (int64ToFloat64 (logExponent x)))
    else none
  else none

/-- A lower bound for the reciprocal of the computed logarithm. The scale
is divisible by 1 through 5 so powers of two keep their exact digit count. -/
private def scale : Nat := 60000000000000

private def factor (d : _root_.Rat) : Nat := ((scale : _root_.Rat) / d).floor.toNat

private def enough (b r : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (2^(n+1) ≤ b^((n+1)*r/scale + 1)) && enough b r n

private def checkBase (b : Nat) : Bool :=
  match checkedLog (int64ToFloat64 (W64 b)) with
  | none => false
  | some log =>
    match binary64.decode log with
    | .finite false d => decide (1 ≤ d ∧ (factor d : _root_.Rat) * d ≤ scale) && enough b (factor d) 4096
    | _ => false

private theorem checkedLog_sound {x y v : w64} (h : log2Result x y) (hv : checkedLog x = some v) :
    y = v := by
  simp only [checkedLog] at hv
  split at hv
  · rename_i hn
    specialize h (LogEval.normal (positiveNormal_sound hn))
    split at hv
    · rename_i eq
      rw [ite_eq_left eq] at h
      exact h.trans (Option.some.inj hv)
    rename_i ne
    rw [ite_eq_right ne] at h
    split at hv
    · rename_i guardOK
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at guardOK
      obtain ⟨p,mul,add⟩ := h ⟨positiveNormal_sound guardOK.1, guardOK.2⟩
      unfold Option.bind at hv
      split at hv <;> try contradiction
      rename_i q eq
      unfold float64Encodes Format.encodes at mul add
      rw [eq] at mul
      change p = q at mul
      subst p
      dsimp only at hv
      rw [hv] at add
      exact add
    contradiction
  contradiction

private theorem enough_sound {b n r : Nat} (h : enough b r n = true)
    (i : Nat) (hi : i ≤ n) : 2^i ≤ b^(i*r/scale + 1) ∨ i = 0 := by
  induction n with
  | zero => exact .inr (by omega)
  | succ n ih =>
    simp only [enough, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases eq : i = n+1
    · rw [eq]; exact .inl h.1
    exact ih h.2 (by omega)

private theorem checked_bound {b : Nat} {log : w64} (ok : checkBase b = true)
    (h : log2Result (int64ToFloat64 (W64 b)) log) :
    ∃ d : _root_.Rat, binary64.decode log = .finite false d ∧ (1 ≤ d ∧ (factor d : _root_.Rat) * d ≤ scale) ∧
      enough b (factor d) 4096 = true := by
  unfold checkBase at ok
  split at ok <;> try contradiction
  rename_i v hv
  rw [checkedLog_sound h hv]
  split at ok <;> try contradiction
  rename_i d hd
  exact ⟨d,hd,by simpa using ok⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem check_all : ∀ i : Fin 61, checkBase (i.val + 2) = true := by decide +kernel

/-- For every radix and positive bit length through 64 words the mathematical
quotient gives enough digits. Rounding to nearest preserves the integer lower bound. -/
theorem radix_room {x : Nat} {b n log : w64}
    (lo : 2 ≤ b.toNat) (hi : b.toNat ≤ 62)
    (h : log2Result (int64ToFloat64 b) log) (size : x.log2 + 1 ≤ 4096)
    (bits : sint.Z n = (x.log2 : Int) + 1) :
    outputRoom x b n log := by
  have ok := check_all ⟨b.toNat - 2, by omega⟩
  dsimp only at ok
  rw [Nat.sub_add_cancel lo] at ok
  intro q enc
  obtain ⟨d, hd, ⟨one, bound⟩, fit⟩ := checked_bound ok (log := log) (by
    rw [show W64 (b.toNat : Int) = b by word]; exact h)
  let m := x.log2 + 1
  let k := m * factor d / scale
  have small : m ≤ 2^53 := by unfold m; omega
  have dx := decode_int64ToFloat64 (v := n) (by word)
  rw [show n.toInt = (m : Int) by unfold m; word, Int.natAbs_natCast,
    decide_eq_false (show ¬(m : Int) < 0 by omega)] at dx
  have dp : 0 < d := by grind
  have lower : (k : _root_.Rat) ≤ (m : _root_.Rat) / d := by
    apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)]
    apply Rat.le_of_mul_le_mul_right _ (show (0 : _root_.Rat) < scale by decide)
    rw [Rat.mul_assoc, Rat.mul_comm d, ← Rat.mul_assoc]
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt dp))
      (show ((m : _root_.Rat) * factor d) * d ≤ (m : _root_.Rat) * scale by
        rw [Rat.mul_assoc]; exact Rat.mul_le_mul_of_nonneg_left bound Rat.natCast_nonneg)
    exact_mod_cast (show k * scale ≤ m * factor d from Nat.div_mul_le_self _ _)
  have upper : (m : _root_.Rat) / d ≤ m := by
    apply Rat.le_of_mul_le_mul_right _ dp
    rw [Rat.div_mul_cancel (Rat.ne_of_gt dp)]
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left one (Rat.natCast_nonneg (a := m))
  have kn : k ≤ m := by exact_mod_cast Rat.le_trans lower upper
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
  refine ⟨r.floor,float64Trunc_of_decode decode,Int.le_trans (Int.natCast_nonneg _) kl,by omega,?_⟩
  have bound : 2^m ≤ b.toNat^(k+1) :=
    (enough_sound fit m size).resolve_right (by unfold m; omega)
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.le_trans bound (Nat.pow_le_pow_right (by omega) (by omega)))

end Perennial.math.big
