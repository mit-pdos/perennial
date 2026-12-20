/-
Recursive division drops B-1 low words from both operands, where B is
half the divisor length. The recursive quotient is at most one too large.
-/
module

public import Perennial.Proof.math.big.LongDivision
public import Perennial.Proof.math.big.Karatsuba

@[expose] public section

namespace Perennial.math.big

theorem radix_add (i j : Nat) : radix (i+j) = radix i * radix j := Int.pow_add _ _ _

theorem radix_mono {i j : Nat} (h : i ≤ j) : radix i ≤ radix j := by
  unfold radix
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2^64) h

theorem scaledDivisor.drop {vs : List w64} (hv : scaledDivisor vs)
    (s : Nat) (hs : s + 2 ≤ vs.length) : scaledDivisor (vs.drop s) := by
  unfold scaledDivisor
  rw [List.length_drop, wordAt, List.getElem?_drop, show s + (vs.length - s - 1) = vs.length - 1 by omega]
  exact ⟨by omega, hv.2⟩

theorem scaledDivisor.lower {vs : List w64} (hv : scaledDivisor vs) :
    radix vs.length ≤ 2 * natValue vs := by
  obtain ⟨hn, ha⟩ := hv
  have h := (suffix_bounds vs 0 (vs.length - 1)).1
  rw [Nat.zero_add, List.drop_zero, suffix_digit, Nat.sub_add_cancel (by omega), List.drop_length,
    natValue, Int.mul_zero, Int.add_zero] at h
  have hm := Int.mul_le_mul_of_nonneg_left ha (Int.le_of_lt (radix_pos (vs.length - 1)))
  have he := radix_succ (vs.length - 1)
  rw [Nat.sub_add_cancel (by omega)] at he
  omega

/-- D is the high part of the divisor with its low s words zeroed.
L contains the low s words. U is one dividend window. -/
structure WideWindow (n B s : Nat) (U D L : Int) : Prop where
  half : 2 * B ≤ n
  cut : s + 1 = B
  high : radix n ≤ 2 * D
  low : 0 ≤ L ∧ L < radix s
  bound : U < radix (n+B)

theorem wide_window (vs : List w64) (B s : Nat) (U : Int)
    (hv : scaledDivisor vs) (hn : 40 ≤ vs.length)
    (hb : B = vs.length / 2) (hs : s = B - 1) (hu : U < radix (vs.length+B)) :
    WideWindow vs.length B s U (radix s * natValue (vs.drop s)) (natValue (vs.take s)) := by
  have hv' := (hv.drop s (by omega)).lower
  have h := Int.mul_le_mul_of_nonneg_left hv' (Int.le_of_lt (radix_pos s))
  rw [← radix_add, List.length_drop, Nat.add_sub_of_le (by omega), Int.mul_left_comm] at h
  have hl := natValue_lt_radix (vs.take s)
  rw [List.length_take, Nat.min_eq_left (by omega)] at hl
  exact ⟨by omega, by omega, h, ⟨natValue_nonneg _, hl⟩, hu⟩

/-- R is the residual after the recursive call, before subtracting q * L. -/
structure WideEstimate (n B s : Nat) (U D L q R : Int) extends WideWindow n B s U D L where
  nonneg : 0 ≤ q
  div : U = q * D + R
  rem : 0 ≤ R ∧ R < D

namespace WideWindow
variable {n B s : Nat} {U D L : Int} (w : WideWindow n B s U D L)
include w

theorem positive : 0 < D := by have := w.high; have := radix_pos n; omega

theorem fits : U < radix (B+1) * D := by
  have h := Int.mul_le_mul_of_nonneg_left w.high (Int.le_of_lt (radix_pos B))
  have hu := w.bound
  rw [radix_add, Int.mul_comm] at hu
  rw [Int.mul_left_comm] at h
  have hx := Int.mul_pos (radix_pos B) w.positive
  rw [radix_succ, Int.mul_right_comm]
  omega

end WideWindow

namespace WideEstimate
variable {n B s : Nat} {U D L q R : Int} (e : WideEstimate n B s U D L q R)
include e

theorem quotient_bound : q < 2 * radix B := by
  have h := Int.mul_le_mul_of_nonneg_left e.high (Int.le_of_lt (radix_pos B))
  have hu := e.bound
  rw [radix_add, Int.mul_comm] at hu
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt e.positive)
  rw [Int.mul_assoc]
  rw [Int.mul_left_comm] at h
  have := e.div
  have := e.rem
  omega

theorem product_bound : q * L < D := by
  have hl := e.low
  have hb := e.half
  have hs := e.cut
  have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hl.2) e.nonneg
  have hq := Int.mul_lt_mul_of_pos_right e.quotient_bound (radix_pos s)
  rw [Int.mul_assoc, ← radix_add] at hq
  have hm := radix_mono (show B+s+1 ≤ n by omega)
  rw [radix_succ] at hm
  have := radix_pos (B+s)
  have := e.high
  omega

theorem accept (h : q * L ≤ R) :
    U = q * (D+L) + (R - q * L) ∧ 0 ≤ R - q * L ∧ R - q * L < D+L := by
  have := e.rem
  have := e.low
  have := Int.mul_nonneg e.nonneg e.low.1
  rw [Int.mul_add]
  have := e.div
  omega

theorem correct (h : R < q * L) :
    0 < q ∧ R + D ≤ U ∧ U = (q-1) * D + (R+D) ∧
    (q-1) * L ≤ R+D ∧ 0 ≤ R+D - (q-1)*L ∧ R+D - (q-1)*L < D+L := by
  have := e.rem
  have := e.low
  have := e.div
  have := e.product_bound
  have hp : 0 < q := by
    by_cases hz : q = 0
    · rw [hz, Int.zero_mul] at h; omega
    have := e.nonneg; omega
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ q by omega) (Int.le_of_lt e.positive)
  rw [Int.one_mul] at this
  rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.one_mul]
  omega

end WideEstimate

theorem split_value (xs : List w64) (k : Nat) (hk : k ≤ xs.length) :
    natValue xs = natValue (xs.take k) + radix k * natValue (xs.drop k) := by
  have he := natValue_append (xs.take k) (xs.drop k)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at he
  exact he

theorem wide_estimate (us vs : List w64) (B s : Nat) (q r : Int)
    (hv : scaledDivisor vs) (hn : 40 ≤ vs.length)
    (hb : B = vs.length / 2) (hs : s = B - 1) (hl : s ≤ us.length)
    (hu : natValue us < radix (vs.length+B)) (hq : 0 ≤ q)
    (he : natValue (us.drop s) = q * natValue (vs.drop s) + r)
    (hr : 0 ≤ r ∧ r < natValue (vs.drop s)) :
    WideEstimate vs.length B s (natValue us) (radix s * natValue (vs.drop s))
      (natValue (vs.take s)) q (natValue (us.take s) + radix s * r) := by
  have ht := natValue_lt_radix (us.take s)
  rw [List.length_take, Nat.min_eq_left hl] at ht
  refine ⟨wide_window _ _ _ _ hv hn hb hs hu, hq, ?_, ?_, ?_⟩
  · rw [split_value us s hl, he, Int.mul_add, Int.mul_left_comm q]; omega
  · exact Int.add_nonneg (natValue_nonneg _) (Int.mul_nonneg (Int.le_of_lt (radix_pos s)) hr.1)
  have hm := Int.mul_le_mul_of_nonneg_left (show r + 1 ≤ natValue (vs.drop s) by omega)
    (Int.le_of_lt (radix_pos s))
  rw [Int.mul_add, Int.mul_one] at hm
  omega

/-- After a correction the product slice still has its old length. Its
old value already fits below the new partial remainder, so the length
test in cmp cannot make it appear larger. -/
theorem WideEstimate.corrected_length {n B s : Nat} {U D L q R : Int}
    (e : WideEstimate n B s U D L q R) (prod rem : List w64)
    (hp : natNormalized prod) (he : natValue prod = q * L)
    (hr : natValue rem = R+D) : prod.length ≤ rem.length := by
  apply Nat.le_of_not_lt
  intro h
  have := natValue_lt_of_length_lt rem prod hp h
  have := e.product_bound
  have := e.rem
  omega

/-- At a loop boundary the high words of the residual are zero. The
next window can therefore be cropped to n+B words for recursion. -/
structure WideState (us vs qs rs : List w64) (j : Nat) : Prop where
  value : natValue us = natValue qs * natValue vs + natValue rs
  bound : natValue rs < radix (vs.length + j)

namespace WideState
variable {us vs qs rs : List w64} {j : Nat} (st : WideState us vs qs rs j)
include st

theorem window (k B : Nat) (hk : j = k+B) :
    natValue (rs.drop k) < radix (vs.length + B) := by
  have h := st.bound
  rw [show vs.length + j = k + (vs.length + B) by omega, radix_add] at h
  have hl := (suffix_bounds rs 0 k).1
  rw [List.drop_zero, Nat.zero_add] at hl
  exact Int.lt_of_mul_lt_mul_left (Int.lt_of_le_of_lt hl h) (Int.le_of_lt (radix_pos k))

theorem cropped (k B s : Nat) (hk : j = k+B) (hs : s ≤ vs.length+B) :
    natValue (subslice s (vs.length + B) (rs.drop k)) = natValue ((rs.drop k).drop s) := by
  have hb := st.window k B hk
  have hl := (suffix_bounds (rs.drop k) 0 (vs.length + B)).1
  rw [List.drop_zero, Nat.zero_add] at hl
  have hz : natValue ((rs.drop k).drop (vs.length+B)) = 0 := by
    have := natValue_nonneg ((rs.drop k).drop (vs.length+B))
    apply Classical.byContradiction
    intro h
    have hm := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ natValue ((rs.drop k).drop (vs.length+B)) by omega)
      (Int.le_of_lt (radix_pos (vs.length+B)))
    omega
  have he := natValue_append (((rs.drop k).drop s).take (vs.length+B-s))
    (((rs.drop k).drop s).drop (vs.length+B-s))
  rw [List.take_append_drop, List.drop_drop (j := s), Nat.add_sub_of_le hs, hz,
    Int.mul_zero, Int.add_zero] at he
  rw [subslice, List.drop_take]
  exact he.symm

theorem accumulate_fits (k : Nat) (hk : k ≤ rs.length)
    (q r : Int) (hr : 0 ≤ r)
    (he : natValue (rs.drop k) = q * natValue vs + r)
    (hf : natValue us < radix qs.length * natValue vs) :
    natValue qs + radix k * q < radix qs.length := by
  have h := st.value
  rw [split_value rs k hk, he] at h
  have hp := Int.add_nonneg (natValue_nonneg (rs.take k)) (Int.mul_nonneg (Int.le_of_lt (radix_pos k)) hr)
  have heq : natValue us = (natValue qs + radix k * q) * natValue vs +
      (natValue (rs.take k) + radix k * r) := by grind
  exact Int.lt_of_mul_lt_mul_right (by omega) (natValue_nonneg vs)

theorem advance (k : Nat) (hk : k ≤ rs.length)
    (q : Int) (r out : List w64)
    (he : natValue (rs.drop k) = q * natValue vs + natValue r)
    (hr : natValue r < natValue vs)
    (ho : natValue out = natValue qs + radix k * q) :
    WideState us vs out (rs.take k ++ r) k := by
  have ht := natValue_lt_radix (rs.take k)
  have hl : (rs.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
  rw [hl] at ht
  constructor
  · have h := st.value
    rw [split_value rs k hk, he] at h
    rw [natValue_append, hl, ho]
    grind
  rw [natValue_append, hl, Nat.add_comm vs.length, radix_add]
  have hv := natValue_lt_radix vs
  have hm := Int.mul_le_mul_of_nonneg_left (show natValue r + 1 ≤ radix vs.length by omega)
    (Int.le_of_lt (radix_pos k))
  rw [Int.mul_add, Int.mul_one] at hm
  omega

end WideState
end Perennial.math.big
