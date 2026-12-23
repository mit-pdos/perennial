/-
The proof of `internal.strconv.pow10`.
-/
module

public import Perennial.Spec.internal.strconv.pow10
public import Perennial.Spec.internal.strconv.mulLog2_10

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

theorem internal.strconv.pow10.wp_proof
    (wp_mulLog2_10 : internal.strconv.mulLog2_10.spec (GF := GF) (hG := hG)) :
    internal.strconv.pow10.spec (GF := GF) (hG := hG) := by
  intro k ⟨h1, h2⟩
  wp_start as #Hpkg
  ihave #Hinit := internal.strconv.isInit_access $$ Hpkg
  iunfold internal.strconv.isInit at Hinit
  icases Hinit with ⟨-, -, %tab, #Ht, %Hl⟩
  wp_auto
  rw [decide_eq_false (show ¬ sint.Z k < sint.Z (W64 (-348)) by word)]
  wp_auto
  rw [decide_eq_false (show ¬ sint.Z (W64 347) < sint.Z k by word)]
  wp_auto
  rw [ite_eq_left ⟨by word, by word⟩]
  have hlt : (sint.Z (k - W64 (-348))).toNat < tab.arr.length := by rw [Hl]; word
  icases array_acc _ (sint.Z (k - W64 (-348))) _ _ tab _ (by word) (List.getElem?_eq_getElem hlt)
    $$ Ht with ⟨He, -⟩
  wp_auto
  wp_apply wp_mulLog2_10
  wp_end

end proof

end Perennial
