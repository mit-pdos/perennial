/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_caseOrbit : (caseOrbitTab.all fun p => orbitOK (W32 (uint.Z p.1))) = true := by
  decide +kernel

theorem orbitOK_caseRanges_232 : rangesOK ((caseRangesTab.drop 232).take 21) = true := by
  decide +kernel

theorem orbitOK_caseRanges_305 : rangesOK ((caseRangesTab.drop 305).take 1) = true := by
  decide +kernel

theorem orbitOK_caseRanges_321 : rangesOK ((caseRangesTab.drop 321).take 2) = true := by
  decide +kernel

end unicode

end Perennial
