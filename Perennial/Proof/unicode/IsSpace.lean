/-
The proof of `unicode.IsSpace`.
-/
module

public import Perennial.Spec.unicode.IsSpace
public import Perennial.Spec.unicode.isExcludingLatin

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

theorem unicode.IsSpace.wp_proof
    (wp_isExcludingLatin : unicode.isExcludingLatin.spec (GF := GF) (hG := hG)) :
    unicode.IsSpace.spec (GF := GF) (hG := hG) := fun r => by
  wp_start as #Hpkg
  ihave #Hinit := unicode.isInit_access $$ Hpkg
  icases Hinit with ⟨-, -, -, -, %p, %sl, #HW, #HW_, #Hp, #Hsl⟩
  wp_auto
  wp_if_destruct
  · have hl : uint.Z r ≤ 255 := by word
    rw [unicode.isSpace_latin1 r hl]
    repeat' wp_if_destruct
    all_goals (try wp_auto)
    all_goals
      simp (config := { decide := true }) only [*, or_false, false_or, or_true, true_or,
        decide_true, decide_false]
      iapply HΦ; itrivial
  · have hl : 255 < uint.Z r := by word
    wp_apply wp_isExcludingLatin p sl slice.nil (W64 2) unicode.whiteSpaceVal r $$ [Hp Hsl]
    · iframe Hp Hsl
      ipureintro
      refine ⟨rfl, by decide, by simp [unicode.whiteSpaceVal, unicode.whiteSpaceTab]; decide, ?_, ?_⟩
      · simp [unicode.whiteSpaceVal, unicode.whiteSpaceTab]; decide
      · simp only [unicode.whiteSpaceVal, unicode.whiteSpaceTab, List.map, List.mem_cons,
          List.not_mem_nil, _root_.or_false]
        rintro rg (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> (simp only []; decide)
    rw [unicode.whiteSpace_exclLatin r hl]
    iapply HΦ; itrivial

end proof

end Perennial
