/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_caseRanges_0 : rangesOK ((caseRangesTab.drop 0).take 128) = true := by
  decide +kernel

theorem orbitOK_caseRanges_276 : rangesOK ((caseRangesTab.drop 276).take 2) = true := by
  decide +kernel

theorem orbitOK_caseRanges_309 : rangesOK ((caseRangesTab.drop 309).take 2) = true := by
  decide +kernel

/-- On ASCII runes, folding is Go's ASCII case rule: `lo` an upper-case letter and `hi` its
lower case. -/
theorem foldEquiv_ascii_rule : ((List.range 128).all fun a => (List.range 128).all fun b =>
    decide (a < b → ((65 ≤ a ∧ a ≤ 90 ∧ b = a + 32) ↔
      ∃ m, m < cycleLen (W32 a) ∧ foldIter m (W32 a) = W32 b))) = true := by
  decide +kernel

end unicode

end Perennial
