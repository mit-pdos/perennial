/- Buffer sizing for the power-of-two bases in nat.itoa. -/
module

public import Perennial.Golang.Theory.FloatRound
public import Perennial.Spec.math.Log2
public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math

open ieee754

theorem truncated_quotient {x y q : w64} {n d : Nat}
    (hx : x.toInt = n) (hy : y.toInt = d) (hn : n ≤ 2^53) (hd : d ≤ 2^53) (pos : 0 < d)
    (enc : float64Encodes (float64Div (int64ToFloat64 x) (int64ToFloat64 y)) q) :
    ∃ k : Int, float64Trunc q = some k ∧ (n/d : Nat) ≤ k ∧ k ≤ n := by
  have dx := decode_int64ToFloat64 (v := x) (by omega)
  have dy := decode_int64ToFloat64 (v := y) (by omega)
  simp only [hx,hy,Int.natAbs_natCast,decide_eq_false (show ¬(n:Int) < 0 by omega),
    decide_eq_false (show ¬(d:Int) < 0 by omega)] at dx dy
  have dp : (0:Rat) < d := by exact_mod_cast pos
  have inv := Rat.le_of_lt (Rat.inv_pos.mpr dp)
  have cancel (a : Rat) : a * d * (d:Rat)⁻¹ = a := by
    rw [Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt dp),Rat.mul_one]
  have lo : ((n/d : Nat) : Rat) ≤ (n:Rat) / d := by
    have h : ((n/d : Nat) : Rat) * d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
    rw [Rat.div_def]
    simpa only [cancel] using Rat.mul_le_mul_of_nonneg_right h inv
  have hi : (n:Rat) / d ≤ n := by
    have h : (n:Rat) ≤ (n:Rat)*d := by exact_mod_cast Nat.le_mul_of_pos_right n pos
    rw [Rat.div_def]
    simpa only [cancel] using Rat.mul_le_mul_of_nonneg_right h inv
  obtain ⟨r,hr,rep,l,u⟩ := round_between false
    (rep_natCast_le (Nat.le_trans (Nat.div_le_self n d) hn)) (rep_natCast_le hn) lo hi
  unfold float64Div at enc
  rw [Format.div_unseal] at enc
  unfold Format.divDef at enc
  rw [dx,dy] at enc
  simp only [Rat.ne_of_gt dp,↓reduceIte,Bool.false_xor,hr] at enc
  have decode := binary64.decode_of_encodes_rep rep enc
  have lower : ((n/d:Nat):Int) ≤ r.floor := Rat.le_floor_iff.mpr (by rw [Rat.intCast_natCast]; exact l)
  have upper : (r.floor:Rat) ≤ ((n:Int):Rat) := by
    rw [Rat.intCast_natCast]; exact Rat.le_trans (Rat.floor_le _) u
  exact ⟨r.floor,float64Trunc_of_decode decode,lower,by exact_mod_cast upper⟩

namespace big

def packedRadix (b : Nat) : Prop := ∃ d : Nat, 1 ≤ d ∧ d ≤ 5 ∧ b = 2^d

theorem packedRadix.bounds {base : w64} (h : packedRadix base.toNat) :
    (2 ≤ sint.Z base ∧ sint.Z base ≤ 62) ∧ base = base &&& -base := by
  obtain ⟨d,lo,hi,val⟩ := h
  have eq : base = W64 (↑((2:Nat)^d) : Int) := by rw [← val]; word
  subst base
  rcases show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega with rfl|rfl|rfl|rfl|rfl <;> decide

set_option maxHeartbeats 1200000 in
theorem packed_log {b log : w64} {d : Nat}
    (h : log2Result (int64ToFloat64 b) log) (lo : 1 ≤ d) (hi : d ≤ 5)
    (val : b.toNat = 2^d) : log = int64ToFloat64 (W64 d) := by
  have eq : b = W64 (↑((2:Nat)^d) : Int) := by rw [← val]; word
  subst b
  rcases show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega with rfl|rfl|rfl|rfl|rfl <;>
    specialize h (by unfold normal64; decide +kernel) <;>
    rw [ite_eq_left (by decide +kernel)] at h <;> rw [h] <;> congr 1 <;> decide +kernel

def outputRoom (x : Nat) (base n log : w64) : Prop :=
  ∀ q, float64Encodes (float64Div (int64ToFloat64 n) log) q →
    ∃ k : Int, float64Trunc q = some k ∧ 0 ≤ k ∧ k ≤ 2^63-3 ∧ x < base.toNat^(k.toNat+1)

theorem packed_room {x : Nat} {base n log : w64} (h : log2Result (int64ToFloat64 base) log)
    (packed : packedRadix base.toNat) (size : x.log2+1 ≤ 2^53)
    (bits : sint.Z n = (x.log2 : Int)+1) : outputRoom x base n log := by
  obtain ⟨d,lo,hi,val⟩ := packed
  rw [packed_log h lo hi val]
  intro q enc
  obtain ⟨k,trunc,l,u⟩ := truncated_quotient (n := x.log2+1) (d := d) (by word)
    (by word) size (by omega) lo enc
  refine ⟨k,trunc,Int.le_trans (Int.natCast_nonneg _) l,by omega,?_⟩
  rw [val,← Nat.pow_mul]
  apply Nat.lt_of_lt_of_le Nat.lt_log2_self
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_comm]
  exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul lo).mp (by omega))

end big

end Perennial.math
