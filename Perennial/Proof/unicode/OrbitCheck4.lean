/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_caseRanges_196 : rangesOK ((caseRangesTab.drop 196).take 36) = true := by
  decide +kernel

theorem orbitOK_caseRanges_306 : rangesOK ((caseRangesTab.drop 306).take 3) = true := by
  decide +kernel

theorem orbitOK_caseRanges_325 : rangesOK ((caseRangesTab.drop 325).take 2) = true := by
  decide +kernel

end unicode

end Perennial
