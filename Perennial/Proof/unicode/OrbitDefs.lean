/-
The orbits of `SimpleFold` (`simpleFoldOf`): the definitions of `Orbit.lean`, apart from its
checks of Go's tables (`OrbitCheck*.lean`, separate modules so that they are checked in
parallel).
-/
module

public import Perennial.Proof.unicode.Base

@[expose] public section

namespace Perennial

namespace unicode

/-- `SimpleFold` applied `k` times. -/
def foldIter : Nat → w32 → w32
  | 0, r => r
  | k + 1, r => foldIter k (simpleFoldOf r)

/-- `a` and `b` are equivalent under Unicode simple case folding: `b` is in the orbit of `a`
under `SimpleFold`. -/
def foldEquiv (a b : w32) : Prop := ∃ k, foldIter k a = b

/-- The length of `r`'s orbit (at most 4 in Go's tables; `0` if longer). -/
def cycleLen (r : w32) : Nat :=
  if foldIter 1 r = r then 1 else if foldIter 2 r = r then 2 else if foldIter 3 r = r then 3
  else if foldIter 4 r = r then 4 else 0

/-- `r`'s orbit is a cycle in which every rune above `r` is reached through runes between `r`
and it: what makes `EqualFold`'s search (`SimpleFold` from `r` until `r` or a rune at least the
target) find every target in the orbit. -/
def orbitOK (r : w32) : Bool :=
  decide (cycleLen r ≠ 0) && (List.range (cycleLen r)).all fun m => (List.range m).all fun j =>
    decide (j = 0 ∨ ¬ sint.Z r < sint.Z (foldIter m r) ∨
      (foldIter j r ≠ r ∧ sint.Z (foldIter j r) < sint.Z (foldIter m r)))

/-- The orbit check of the runes of the case ranges `ts` (`orbitOK_caseRanges`). -/
def rangesOK (ts : List CaseRangeT) : Bool :=
  ts.all fun t => (List.range' (sint.Z t.1).toNat ((sint.Z t.2.1 - sint.Z t.1).toNat + 1)).all
    fun n => orbitOK (W32 n)

theorem rangesOK_split (k : Nat) (ts : List CaseRangeT) (h₁ : rangesOK (ts.take k) = true)
    (h₂ : rangesOK (ts.drop k) = true) : rangesOK ts = true := by
  rw [← List.take_append_drop k ts]
  simp only [rangesOK, List.all_append, Bool.and_eq_true] at *
  exact ⟨h₁, h₂⟩

end unicode

end Perennial
