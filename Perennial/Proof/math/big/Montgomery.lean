/- Word-by-word Montgomery reduction for an odd modulus. -/
module

public import Perennial.Proof.math.big.Product
public import Perennial.Proof.math.big.Carry

@[expose] public section

namespace Perennial.math.big

def montCarry (c a b : w64) : w64 :=
  if uint.Z (c+a) < uint.Z a ∨ uint.Z (c+a+b) < uint.Z b then W64 1 else W64 0

theorem mont_carry (c a b : w64) (h : uint.Z c ≤ 1) :
    uint.Z (montCarry c a b) ≤ 1 ∧
      uint.Z (c+a+b) + 2^64 * uint.Z (montCarry c a b) = uint.Z c + uint.Z a + uint.Z b := by
  unfold montCarry
  split <;> constructor <;> word

/-- The multiplier chosen using the low word forces the next low word to zero. -/
theorem mont_cancel (m : Int) (k w d : w64) (n : Nat) (hn : 0 < n)
    (us vs : List w64) (hk : (2 : Int)^64 ∣ m * uint.Z k + 1)
    (he : natValue vs + radix n * uint.Z d = natValue (w :: us) + m * uint.Z (w*k)) :
    natValue vs = 2^64 * natValue (vs.drop 1) := by
  obtain ⟨a, ha⟩ := hk
  have hw := split_product w k
  let b := uint.Z (W64 (uint.Z w * uint.Z k / 2^64))
  change uint.Z (w*k) + 2^64*b = _ at hw
  have hr : radix n = radix (n-1) * 2^64 := by rw [← radix_succ, Nat.sub_add_cancel hn]
  rw [natValue, hr] at he
  have hd : (2 : Int)^64 ∣ natValue vs := by
    refine ⟨natValue us + uint.Z w * a - m*b - radix (n-1)*uint.Z d, ?_⟩
    grind
  cases vs with
  | nil => simp [natValue]
  | cons v vs =>
    rw [natValue] at hd
    have h := Int.dvd_sub hd (Int.dvd_mul_right ((2 : Int)^64) (natValue vs))
    rw [Int.add_sub_cancel, Int.dvd_iff_emod_eq_zero,
      Int.emod_eq_of_lt (by word) (by word)] at h
    simp only [natValue, h, Int.zero_add, List.drop_succ_cons, List.drop_zero]

/-- The discarded low words encode the multiple of m added so far. -/
structure MontgomeryState (n i : Nat) (x y m v : Int) (c : w64) : Prop where
  carry : uint.Z c ≤ 1
  multiple : ∃ q : Int, 0 ≤ q ∧ q < radix i ∧ radix i * (v + radix n * uint.Z c) = x*y + m*q

namespace MontgomeryState

variable {n i : Nat} {x y m v : Int} {c : w64}

theorem start (n : Nat) (x m : Int) : MontgomeryState n 0 x 0 m 0 (W64 0) := by
  refine ⟨by decide, 0, by decide, by decide, ?_⟩
  simp only [Int.mul_zero, Int.add_zero, show uint.Z (W64 0) = 0 by rfl]

theorem step (s : MontgomeryState n i x y m v c) (hn : 0 < n) (d t a b : w64) (u w : Int)
    (h1 : u + radix n * uint.Z a = v + x * uint.Z d)
    (h2 : 2^64*w + radix n * uint.Z b = u + m * uint.Z t) :
    MontgomeryState n (i+1) x (y + radix i * uint.Z d) m
      (w + radix (n-1) * uint.Z (c+a+b)) (montCarry c a b) := by
  obtain ⟨hc, he⟩ := mont_carry c a b s.carry
  obtain ⟨q, hq, hq', eq⟩ := s.multiple
  refine ⟨hc, q + radix i * uint.Z t, ?_, ?_, ?_⟩
  · have : 0 ≤ radix i := Int.le_of_lt (Int.pow_pos (by decide))
    exact Int.add_nonneg hq (Int.mul_nonneg this (by word))
  · have h := Int.mul_le_mul_of_nonneg_left (show uint.Z t ≤ 2^64-1 by word)
      (show 0 ≤ radix i from Int.le_of_lt (Int.pow_pos (by decide)))
    rw [Int.mul_sub, Int.mul_one] at h
    rw [radix_succ]
    omega
  have hr : radix n = radix (n-1)*2^64 := by rw [← radix_succ, Nat.sub_add_cancel hn]
  rw [radix_succ]
  grind

theorem overflow (s : MontgomeryState n n x y m v c) (hc : c ≠ W64 0)
    (hx : 0 ≤ x) (hx' : x < radix n) (hy : 0 ≤ y) (hy' : y < radix n) (hm : 0 < m) :
    v < m := by
  obtain ⟨q, _, hq, eq⟩ := s.multiple
  have hc' := s.carry
  rw [show uint.Z c = 1 by word, Int.mul_one, Int.mul_add] at eq
  have h1 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hx') hy
  have h2 := Int.mul_lt_mul_of_pos_left hy' (show 0 < radix n by omega)
  have h3 := Int.mul_lt_mul_of_pos_left hq hm
  rw [Int.mul_comm m (radix n)] at h3
  exact Int.lt_of_mul_lt_mul_left (by omega : radix n*v < radix n*m) (by omega)

theorem finish (s : MontgomeryState n n x y m v c) (z : Int)
    (hz : z = v + radix n * uint.Z c - m * uint.Z c) :
    m ∣ radix n * z - x*y ∧ (x < radix n → 0 < m → y = 1 → z ≤ m) := by
  obtain ⟨q, _, hq, eq⟩ := s.multiple
  constructor
  · refine ⟨q - radix n * uint.Z c, ?_⟩
    grind
  intro hx hm hy
  rw [hy, Int.mul_one] at eq
  have h1 := Int.mul_lt_mul_of_pos_left hq hm
  rw [Int.mul_comm m (radix n)] at h1
  have h2 := Int.mul_nonneg (Int.le_of_lt hm) (show 0 ≤ uint.Z c by word)
  have h3 : v + radix n * uint.Z c < m + 1 := by
    apply Int.lt_of_mul_lt_mul_left (a := radix n)
    · rw [eq, Int.mul_add, Int.mul_one]; omega
    exact Int.le_of_lt (Int.pow_pos (by decide))
  omega

theorem subtract (s : MontgomeryState n n x y m v c) (hc : c ≠ W64 0)
    (hx : 0 ≤ x) (hx' : x < radix n) (hy : 0 ≤ y) (hy' : y < radix n) (hm : 0 < m)
    (z : Int) (borrow : w64) (hz : 0 ≤ z) (hb : uint.Z borrow ≤ 1)
    (he : z - radix n * uint.Z borrow = v - m) :
    m ∣ radix n*z - x*y ∧ (x < radix n → 0 < m → y = 1 → z ≤ m) := by
  have hv := s.overflow hc hx hx' hy hy' hm
  have hb' : uint.Z borrow = 1 := by
    by_cases h : uint.Z borrow = 0
    · rw [h, Int.mul_zero] at he; omega
    word
  have hc' := s.carry
  rw [hb', Int.mul_one] at he
  apply s.finish
  rw [show uint.Z c = 1 by word, Int.mul_one, Int.mul_one]
  omega

end MontgomeryState

end Perennial.math.big
