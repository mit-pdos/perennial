/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_caseRanges_265 : rangesOK ((caseRangesTab.drop 265).take 5) = true := by
  decide +kernel

theorem orbitOK_caseRanges_270 : rangesOK ((caseRangesTab.drop 270).take 6) = true := by
  decide +kernel

theorem orbitOK_caseRanges_278 : rangesOK ((caseRangesTab.drop 278).take 8) = true := by
  decide +kernel

end unicode

end Perennial
