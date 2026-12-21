/-
The most significant unequal word determines the order of two magnitudes.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

theorem natValue_lt_of_length_lt (xs ys : List w64) (hn : natNormalized ys)
    (h : xs.length < ys.length) : natValue xs < natValue ys := by
  induction xs generalizing ys with
  | nil => exact natValue_pos ys (by intro he; simp [he] at h) hn
  | cons x xs ih =>
    rcases ys with _ | ⟨y, _ | ⟨z, zs⟩⟩
    · simp at h
    · simp at h
    have ht := ih (z :: zs) (by simpa [natNormalized] using hn) (by simpa using h)
    have hx : uint.Z x < 2 ^ 64 := by word
    have hy : 0 ≤ uint.Z y := by word
    simp only [natValue] at ht ⊢
    omega

/-- Appending equal high words preserves the difference of equal-length prefixes. -/
theorem natValue_cancel_high (xs ys : List w64) (v : w64) (hl : xs.length = ys.length) :
    natValue (xs ++ [v]) - natValue (ys ++ [v]) = natValue xs - natValue ys := by
  induction xs generalizing ys with
  | nil => have he : ys = [] := List.eq_nil_of_length_eq_zero hl.symm; simp [he]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have := ih ys (by simpa using hl)
      simp only [List.cons_append, natValue]
      omega

theorem natValue_lt_high (xs ys : List w64) (u v : w64) (hl : xs.length = ys.length)
    (hu : uint.Z u < uint.Z v) : natValue (xs ++ [u]) < natValue (ys ++ [v]) := by
  induction xs generalizing ys with
  | nil => have he : ys = [] := List.eq_nil_of_length_eq_zero hl.symm; simp [he, natValue, hu]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have := ih ys (by simpa using hl)
      have hx : uint.Z x < 2 ^ 64 := by word
      have hy : 0 ≤ uint.Z y := by word
      simp only [List.cons_append, natValue]
      omega

end Perennial.math.big
