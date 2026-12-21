/- Integer mantissas in the temporary Float used by Int.Float64. -/
module

public import Perennial.Proof.math.big.DivisionScaling
public import Perennial.Proof.math.big.Length
public import Perennial.Proof.math.big.Bit
public import Perennial.Proof.math.big.Truncation

@[expose] public section

namespace Perennial.math.big

/-- The binary point sits just before the leading one. Scaling the integer
by the unused low bits leaves its full precision in the mantissa. -/
structure IntegerMantissa (x : Nat) (ws : List w64) : Prop where
  positive : 0 < x
  high : radix ws.length ≤ 2 * natValue ws
  width : x.log2+1 ≤ 64*ws.length
  padding : 64*ws.length - (x.log2+1) < 64
  value : natValue ws = (x : Int) * 2^(64*ws.length-(x.log2+1))

variable {x : Nat} {ws : List w64}

theorem IntegerMantissa.of_shift (hx : 0 < x) (s : Nat) (hs : s < 64)
    (he : natValue ws = (x : Int) * 2^s) (hi : radix ws.length ≤ 2 * natValue ws) :
    IntegerMantissa x ws := by
  have pos : 0 < natValue ws := by have := radix_pos ws.length; omega
  have a := natValue_lt_radix ws
  have b := hi
  rw [radix,← Int.pow_mul] at a b
  have len := bit_length_log _ _ pos ⟨a,b⟩
  have h : (natValue ws).toNat.log2 = x.log2 + s := by
    obtain ⟨lo,up⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt hx)).mp (rfl : x.log2 = x.log2)
    rw [he,← show ((2^s : Nat) : Int) = 2^s by simp,← Int.natCast_mul,Int.toNat_natCast]
    apply (Nat.log2_eq_iff (Nat.ne_of_gt (Nat.mul_pos hx (Nat.two_pow_pos s)))).mpr
    rw [show x.log2+s+1 = x.log2+1+s by omega,Nat.pow_add,Nat.pow_add _ (x.log2+1)]
    exact ⟨Nat.mul_le_mul_right _ lo,Nat.mul_lt_mul_of_pos_right up (Nat.two_pow_pos _)⟩
  exact ⟨hx,hi,by omega,by omega,by rw [show 64*ws.length-(x.log2+1) = s by omega]; exact he⟩

theorem IntegerMantissa.length_pos (h : IntegerMantissa x ws) : 0 < ws.length := by
  have := h.width; omega

theorem IntegerMantissa.normal (h : IntegerMantissa x ws) : natNormalized ws := by
  have len := h.length_pos
  have hi := h.high
  have top := (top_bounds ws len).2
  rw [wordAt_eq _ _ (by omega)] at top
  have ne : ws ≠ [] := by intro e; simp [e] at len
  rw [natNormalized,List.getLast?_eq_some_getLast ne,List.getLast_eq_getElem]
  intro e
  rw [Option.some.inj e,show uint.Z (W64 0) = 0 by decide,Int.zero_add,Int.mul_one] at top
  have hr := radix_succ (ws.length-1)
  rw [Nat.sub_add_cancel len] at hr
  have := radix_pos (ws.length-1)
  omega


theorem IntegerMantissa.divisible (h : IntegerMantissa x ws) (k : Nat)
    (le : k ≤ 64*ws.length - (x.log2+1)) : (2:Int)^k ∣ natValue ws := by
  rw [h.value]
  generalize 64*ws.length - (x.log2+1) = n at *
  refine ⟨2^(n-k) * x,?_⟩
  rw [← Int.mul_assoc,← Int.pow_add,Nat.add_sub_of_le le,Int.mul_comm]

theorem IntegerMantissa.exact (h : IntegerMantissa x ws) (k : Nat)
    (lt : k < 64*ws.length - (x.log2+1)) :
    bitAt (natValue ws) k = 0 ∧ natValue ws % 2^k = 0 := by
  obtain ⟨y,he⟩ := h.divisible (k+1) lt
  rw [Int.pow_succ, Int.mul_assoc] at he
  rw [bitAt,he,Int.mul_ediv_cancel_left _ (Int.ne_of_gt (Int.pow_pos (by decide))),
    Int.mul_emod_right,Int.mul_emod_right]
  exact ⟨rfl,rfl⟩

theorem IntegerMantissa.clear (h : IntegerMantissa x ws) (k : w64) (a : w64)
    (head : ws[0]? = some a) (le : k.toNat ≤ 64*ws.length - (x.log2+1)) :
    a &&& ~~~((W64 1 <<< k) - W64 1) = a := by
  have small := h.padding
  have low := Int.emod_eq_zero_of_dvd (h.divisible k.toNat le)
  have eq : a &&& ((W64 1 <<< k) - W64 1) = 0 := by
    have hm := mask_word a k (by omega)
    cases ws with
    | nil => contradiction
    | cons w xs =>
      have he : w = a := Option.some.inj head
      subst w
      rw [natValue,show (2:Int)^64 = 2^k.toNat * 2^(64-k.toNat) by
        rw [← Int.pow_add,Nat.add_sub_of_le (by omega)],Int.mul_assoc,Int.add_mul_emod_self_left] at low
      word
  have he := @BitVec.and_or_distrib_left 64 a ((W64 1 <<< k) - W64 1) (~~~((W64 1 <<< k) - W64 1))
  rw [BitVec.or_not_self,BitVec.and_allOnes,eq,show (0:w64) = 0#64 by rfl,BitVec.zero_or] at he
  exact he.symm

end Perennial.math.big
