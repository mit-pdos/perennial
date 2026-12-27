/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_caseRanges_170 : rangesOK ((caseRangesTab.drop 170).take 16) = true := by
  decide +kernel

theorem orbitOK_caseRanges_286 : rangesOK ((caseRangesTab.drop 286).take 19) = true := by
  decide +kernel

theorem orbitOK_caseRanges_317 : rangesOK ((caseRangesTab.drop 317).take 4) = true := by
  decide +kernel

end unicode

end Perennial
