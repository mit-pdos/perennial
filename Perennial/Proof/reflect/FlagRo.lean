/-
`flagRo f`: what Go's `flag.ro` (`reflect/value.go`) returns for the flag `f`, the read-only bit
that a `Value` obtained from one with flag `f` gets.
-/
module

public import Perennial.Proof.reflect.Base

@[expose] public section

noncomputable section

namespace Perennial

namespace reflect

/-- `f.ro()`: `flagStickyRO` (32) if `f` has a read-only bit (`flagStickyRO` or `flagEmbedRO`,
together 96), else 0. -/
def flagRo (f : w64) : w64 := if f &&& W64 96 = W64 0 then W64 0 else W64 32

theorem flagRo_of_exported {f : w64} (h : f &&& W64 96 = W64 0) : flagRo f = W64 0 :=
  ite_eq_left h

theorem flagRo_of_ro {f : w64} (h : f &&& W64 96 ≠ W64 0) : flagRo f = W64 32 :=
  ite_eq_right h

/-- The kind of a value is not `Invalid` (0), so its flag is not zero. -/
theorem kindOf_pos {u : go.GoType} [GooseExts] [GoGlobalContext] [GoSemanticsFunctions] {k : Nat}
    (h : go.kindOf u = some k) : 0 < k := by
  unfold go.kindOf at h
  split at h <;> try (cases h; omega)
  simp only [List.find?] at h
  repeat (first | (split at h <;> try (cases h; omega)) | (simp at h; omega))
  all_goals simp_all

theorem kindFlag_ne_zero (k : Nat) (h0 : 0 < k) (h1 : k < 27) :
    W64 k ≠ W64 0 ∧ W64 k ||| W64 128 ≠ W64 0 := by
  have h : ∀ k : Nat, k < 27 → 0 < k → W64 k ≠ W64 0 ∧ W64 k ||| W64 128 ≠ W64 0 := by decide
  exact h k h1 h0

end reflect

end Perennial
