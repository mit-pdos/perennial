/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_caseRanges_162 : rangesOK ((caseRangesTab.drop 162).take 2) = true := by
  decide +kernel

theorem orbitOK_caseRanges_164 : rangesOK ((caseRangesTab.drop 164).take 6) = true := by
  decide +kernel

theorem orbitOK_caseRanges_186 : rangesOK ((caseRangesTab.drop 186).take 1) = true := by
  decide +kernel

end unicode

end Perennial
