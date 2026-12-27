/-
Checks of Go's tables for `Orbit.lean`, by the kernel (`decide +kernel`): a module of their own
so that the checks are elaborated in parallel with one another.
-/
module

public import Perennial.Proof.unicode.OrbitDefs

@[expose] public section

namespace Perennial

namespace unicode

theorem orbitOK_ascii : ((List.range 128).all fun n => orbitOK (W32 n)) = true := by
  decide +kernel

theorem orbitOK_caseRanges_128 : rangesOK ((caseRangesTab.drop 128).take 29) = true := by
  decide +kernel

theorem orbitOK_caseRanges_253 : rangesOK ((caseRangesTab.drop 253).take 12) = true := by
  decide +kernel

theorem orbitOK_caseRanges_323 : rangesOK ((caseRangesTab.drop 323).take 2) = true := by
  decide +kernel

end unicode

end Perennial
