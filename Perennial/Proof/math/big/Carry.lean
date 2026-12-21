/-
Combining word-vector results across the boundary between two slices.
-/
module

public import Perennial.Proof.math.big.Vector

@[expose] public section

namespace Perennial.math.big

theorem natValue_lt_radix (xs : List w64) : natValue xs < radix xs.length := by
  induction xs with
  | nil => decide
  | cons w xs ih =>
    have hw : uint.Z w < 2 ^ 64 := by word
    rw [List.length_cons, radix_succ, natValue]
    omega

/-- If the mathematical result is nonnegative, a borrow beyond the
most significant word is impossible. -/
theorem no_borrow (zs : List w64) (c : w64) (v : Int) (hv : 0 ≤ v)
    (he : natValue zs - radix zs.length * uint.Z c = v) :
    c = W64 0 ∧ natValue zs = v := by
  have hc : c = W64 0 := by
    apply Classical.byContradiction
    intro h
    have hlt := natValue_lt_radix zs
    have hn := natValue_nonneg zs
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ uint.Z c by word)
      (show 0 ≤ radix zs.length by omega)
    omega
  rw [hc, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.sub_zero] at he
  exact ⟨hc, he⟩

theorem sub_join (xs ys lo hi : List w64) (n : Nat) (c f : w64)
    (hn : n ≤ xs.length) (hl : lo.length = n)
    (hlo : natValue lo - radix n * uint.Z c = natValue (xs.take n) - natValue ys)
    (hhi : natValue hi - radix hi.length * uint.Z f = natValue (xs.drop n) - uint.Z c) :
    natValue (lo ++ hi) - radix (lo ++ hi).length * uint.Z f = natValue xs - natValue ys := by
  have hx := natValue_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at hx
  have hr : radix (n + hi.length) = radix n * radix hi.length := Int.pow_add _ _ _
  rw [natValue_append, List.length_append, hl, hr]
  have := congrArg (fun v => radix n * v) hhi
  grind

theorem add_join (xs ys lo hi : List w64) (n : Nat) (c f : w64)
    (hn : n ≤ xs.length) (hl : lo.length = n)
    (hlo : natValue lo + radix n * uint.Z c = natValue (xs.take n) + natValue ys)
    (hhi : natValue hi + radix hi.length * uint.Z f = natValue (xs.drop n) + uint.Z c) :
    natValue ((lo ++ hi) ++ [f]) = natValue xs + natValue ys := by
  have hx := natValue_append (xs.take n) (xs.drop n)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hn] at hx
  have hr : radix (n + hi.length) = radix n * radix hi.length := Int.pow_add _ _ _
  rw [natValue_snoc, natValue_append, List.length_append, hl, hr]
  have := congrArg (fun v => radix n * v) hhi
  grind
end Perennial.math.big
