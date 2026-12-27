/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_caseRanges_157 : rangesOK ((caseRangesTab.drop 157).take 5) = true := by
  decide +kernel

theorem orbitOK_caseRanges_187 : rangesOK ((caseRangesTab.drop 187).take 9) = true := by
  decide +kernel

theorem orbitOK_caseRanges_311 : rangesOK ((caseRangesTab.drop 311).take 6) = true := by
  decide +kernel

theorem orbitOK_caseRanges_327 : rangesOK (caseRangesTab.drop 327) = true := by
  decide +kernel

end unicode

end Perennial
