/- Arithmetic invariants shared by the multiprecision and word GCD loops. -/
module

public import Perennial.Proof.math.big.Lehmer

@[expose] public section

namespace Perennial.math.big

/-- The second column of the transformation is implicit in Go. Its determinant
allows recovery of both inputs from the current pair, including at termination. -/
structure GcdState (a b A B u v : Int) : Prop where
  positive : 0 < A
  nonneg : 0 ≤ B
  ordered : B ≤ A
  matrix : ∃ c d : Int, A = a*u + b*c ∧ B = a*v + b*d ∧ (u*d - v*c = 1 ∨ u*d - v*c = -1)
  opposite : (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v)
  bounded : -b ≤ u ∧ u ≤ b
  unit : b = 1 → (B = 1 ∧ v = 0) ∨ (B = 0 ∧ u = 0)

namespace GcdState

variable {a b A B u v : Int}

theorem start (ha : 0 < a) (hb : 0 < b) (h : b ≤ a) :
    GcdState a b a b 1 0 :=
  ⟨ha, by omega, h, ⟨0, 1, by simp⟩, by omega, by omega, by omega⟩

theorem swapped (ha : 0 < a) (hb : 0 < b) (h : a < b) :
    GcdState a b b a 0 1 :=
  ⟨hb, by omega, Int.le_of_lt h, ⟨1, 0, by simp⟩, by omega, by omega, by omega⟩

private theorem bounds (ha : 0 < A) (hb : 0 ≤ B)
    (hs : (0 ≤ u ∧ v ≤ 0) ∨ (u ≤ 0 ∧ 0 ≤ v))
    (he : u*B - v*A = b ∨ u*B - v*A = -b) (h : 0 ≤ b) :
    (-b ≤ v ∧ v ≤ b) ∧ (0 < B → -b ≤ u ∧ u ≤ b) := by
  have hv := Int.mul_nonneg (a := v) (b := A-1)
  have hv' := Int.mul_nonneg (a := -v) (b := A-1)
  have hu := Int.mul_nonneg (a := u) (b := B)
  have hu' := Int.mul_nonneg (a := -u) (b := B)
  have hw := Int.mul_nonneg (a := u) (b := B-1)
  have hw' := Int.mul_nonneg (a := -u) (b := B-1)
  simp only [Int.neg_mul, Int.mul_sub, Int.mul_one] at *
  omega

private theorem identity (s : GcdState a b A B u v) :
    u*B - v*A = b ∨ u*B - v*A = -b := by
  obtain ⟨c, d, rfl, rfl, hd⟩ := s.matrix
  have he : u*(a*v + b*d) - v*(a*u + b*c) = b*(u*d - v*c) := by grind
  rw [he]
  rcases hd with hd|hd <;> simp [hd]

/-- The current divisor and its coefficient of the first input never exceed
the original second input in magnitude, even if the first input is much larger. -/
theorem divisor_bounds (s : GcdState a b A B u v) (hb : 0 ≤ b) :
    (B.natAbs : Int) ≤ b ∧ (v.natAbs : Int) ≤ b := by
  have pos := s.positive
  have ord := s.ordered
  have nn := s.nonneg
  have id := s.identity
  have hv := (bounds pos nn s.opposite id hb).1
  refine ⟨?_,by omega⟩
  by_cases hu : u = 0
  · rw [hu,Int.zero_mul] at id
    by_cases hz : v = 0
    · obtain ⟨c,d,_,_,det⟩ := s.matrix
      rw [hu,hz,Int.zero_mul,Int.zero_mul] at det; omega
    rcases show 1 ≤ v ∨ v ≤ -1 by omega with h | h
    · have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt pos); omega
    have := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt pos); omega
  rcases s.opposite with h | h
  · have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ u) nn
    have := Int.mul_le_mul_of_nonneg_right h.2 (Int.le_of_lt pos)
    omega
  have := Int.mul_le_mul_of_nonneg_right (by omega : u ≤ -1) nn
  have := Int.mul_nonneg h.2 (Int.le_of_lt pos)
  omega

private theorem transform (s : GcdState a b A B u v) (p q r t : Int)
    (det : p*t - r*q = 1 ∨ p*t - r*q = -1) :
    ∃ c d : Int, A*p + B*q = a*(u*p + v*q) + b*c ∧
      B*t + A*r = a*(v*t + u*r) + b*d ∧
      ((u*p + v*q)*d - (v*t + u*r)*c = 1 ∨ (u*p + v*q)*d - (v*t + u*r)*c = -1) := by
  obtain ⟨c, d, rfl, rfl, hd⟩ := s.matrix
  refine ⟨c*p + d*q, d*t + c*r, by grind, by grind, ?_⟩
  have he : (u*p + v*q)*(d*t + c*r) - (v*t + u*r)*(c*p + d*q) =
      (u*d - v*c)*(p*t - r*q) := by grind
  rw [he]
  rcases hd with hd|hd <;> rcases det with det|det <;> simp [hd, det]

theorem euclidean (s : GcdState a b A B u v) (hb : 0 < B) :
    GcdState a b B (A.tmod B) v (u - A.tdiv B * v) := by
  have ha := s.positive
  have hq := Int.tdiv_nonneg (by omega : 0 ≤ A) (by omega : 0 ≤ B)
  have hr := Int.tmod_lt_of_pos A hb
  have hm := s.transform 0 1 1 (-(A.tdiv B)) (by simp)
  have he : B * -(A.tdiv B) + A = A.tmod B := by
    rw [Int.mul_neg, Int.mul_comm B]
    have := Int.tmod_add_tdiv_mul A B
    omega
  have hv : v * -(A.tdiv B) + u = u - A.tdiv B * v := by
    rw [Int.mul_neg, Int.mul_comm v]
    omega
  simp only [Int.mul_zero, Int.mul_one, Int.zero_add, he, hv] at hm
  refine ⟨hb, Int.tmod_nonneg _ (by omega), by omega, hm, ?_,
    (bounds ha s.nonneg s.opposite s.identity (by have := s.bounded; omega)).1,
    by have := s.unit; have := Int.tmod_nonneg B (Int.le_of_lt ha); omega⟩
  rcases s.opposite with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have := Int.mul_nonneg hq (show 0 ≤ -v by omega)
    rw [Int.mul_neg] at this
    omega
  have := Int.mul_nonneg hq hv
  omega

private theorem signs (s : GcdState a b A B u v) {p q r t : Int}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (0 ≤ u*p - v*q ∧ v*t - u*r ≤ 0) ∨ (u*p - v*q ≤ 0 ∧ 0 ≤ v*t - u*r) := by
  rcases s.opposite with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have h {z : Int} (hz : 0 ≤ z) := Int.mul_nonneg (show 0 ≤ -v by omega) hz
    simp only [Int.neg_mul] at h
    have := h ht
    have := h hq
    have := Int.mul_nonneg hu hp
    have := Int.mul_nonneg hu hr
    omega
  have h {z : Int} (hz : 0 ≤ z) := Int.mul_nonneg (show 0 ≤ -u by omega) hz
  simp only [Int.neg_mul] at h
  have := h hp
  have := h hr
  have := Int.mul_nonneg hv ht
  have := Int.mul_nonneg hv hq
  omega

private theorem reduced (s : GcdState a b A B u v) (p q r t : Int)
    (large : 1 < B)
    (det : p*t - r*q = 1 ∨ p*t - r*q = -1)
    (ord : 0 < B*t + A*r ∧ B*t + A*r ≤ A*p + B*q)
    (hs : (0 ≤ u*p + v*q ∧ v*t + u*r ≤ 0) ∨ (u*p + v*q ≤ 0 ∧ 0 ≤ v*t + u*r)) :
    GcdState a b (A*p + B*q) (B*t + A*r) (u*p + v*q) (v*t + u*r) := by
  have hi := s.identity
  have he : (u*p + v*q)*(B*t + A*r) - (v*t + u*r)*(A*p + B*q) =
      (u*B - v*A)*(p*t - r*q) := by grind
  refine ⟨by omega, by omega, ord.2, s.transform p q r t det, hs,
    (bounds (by omega : 0 < A*p + B*q) (by omega : 0 ≤ B*t + A*r) hs ?_
      (by have := s.bounded; omega)).2 ord.1, by have := s.unit; omega⟩
  rw [he]
  rcases det with hd|hd <;> simp only [hd, Int.mul_one, Int.mul_neg] <;> omega

theorem simulate (s : GcdState a b A B u v) {p r q t : w64} {even : Bool}
    (large : 1 < B)
    (h : LehmerReduction A B (uint.Z p) (uint.Z r) (uint.Z q) (uint.Z t) even) :
    GcdState a b (A * signedWord (!even) p + B * signedWord even q)
      (B * signedWord (!even) t + A * signedWord even r)
      (u * signedWord (!even) p + v * signedWord even q)
      (v * signedWord (!even) t + u * signedWord even r) := by
  have hs := s.signs (p := uint.Z p) (q := uint.Z q) (r := uint.Z r) (t := uint.Z t)
    (by word) (by word) (by word) (by word)
  have hd := h.det
  have ho := h.order
  apply s.reduced _ _ _ _ large
  · cases even <;> simp only [signedWord, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Int.mul_neg, Int.neg_mul, Int.neg_neg] at hd ⊢ <;> omega
  · cases even <;> simp only [signedWord, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Int.neg_mul, Int.mul_comm A, Int.mul_comm B] at ho ⊢ <;> omega
  cases even <;> simp only [signedWord, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Int.mul_neg] <;> omega


theorem finish (s : GcdState a b A 0 u v) :
    A = ↑(Int.gcd a b) ∧ b ∣ A - a*u ∧ -b ≤ u ∧ u ≤ b := by
  obtain ⟨c, d, ha, hb, hd⟩ := s.matrix
  refine ⟨?_, ⟨c, by omega⟩, s.bounded⟩
  apply Int.dvd_antisymm (Int.le_of_lt s.positive) (Int.natCast_nonneg _)
  · have h1 : A*d = a*(u*d - v*c) := by grind
    have h2 : A*(-v) = b*(u*d - v*c) := by grind
    have h3 : A ∣ a ∧ A ∣ b := by
      rcases hd with hd | hd
      · simp [hd] at h1 h2
        exact ⟨⟨d, h1.symm⟩, ⟨-v, h2.symm⟩⟩
      simp [hd, Int.mul_neg] at h1 h2
      exact ⟨⟨-d, by rw [Int.mul_neg]; omega⟩, ⟨v, by omega⟩⟩
    have hp := s.positive
    have he : A = ↑A.toNat := by omega
    rw [he] at h3 ⊢
    exact Int.natCast_dvd_natCast.mpr (Int.dvd_gcd h3.1 h3.2)
  rw [ha]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_left a b))
    (Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right a b))

end GcdState

end Perennial.math.big
