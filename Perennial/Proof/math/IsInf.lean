/-
The proof of `math.IsInf`.
-/
module

public import Perennial.Spec.math.IsInf
public import Perennial.Spec.math.Abs
public import Perennial.Golang.Theory.Float
public import Perennial.Golang.Theory.FloatInt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode ieee754

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

theorem math.IsInf.wp_proof
    (wp_Abs : math.Abs.spec (GF := GF) (hG := hG)) :
    math.IsInf.spec (GF := GF) (hG := hG) := by
  intro f sign
  have h0 : sint.Z (W64 0) = 0 := by decide
  wp_start
  wp_auto
  wp_if_destruct
  · wp_apply wp_Abs
    (try wp_auto)
    wp_end
    ipureintro
    rw [float64_gt_max, decide_eq_true_iff, binary64.decode_abs, h0]
    cases binary64.decode f with
    | nan => simp [FloatValue.withSign]
    | inf s => cases s <;> simp [FloatValue.withSign]
    | finite s m => simp [FloatValue.withSign]
  wp_if_destruct
  · wp_apply wp_float64_neg as %g %Hg
    (try wp_auto)
    wp_end
    ipureintro
    rw [float64_gt_max, decide_eq_true_iff, binary64.decode_of_float64Neg Hg]
    rw [h0] at Hif
    cases binary64.decode f with
    | nan => simp [FloatValue.neg]
    | inf s => cases s <;> simp [FloatValue.neg] <;> omega
    | finite s m => simp [FloatValue.neg]
  wp_end
  ipureintro
  rw [float64_gt_max, decide_eq_true_iff]
  rw [h0] at Hif
  rename_i Hsign
  have hne : sint.Z sign ≠ 0 := fun h => Hsign (BitVec.toInt_inj.mp (h.trans h0.symm))
  cases binary64.decode f with
  | nan => simp
  | inf s => cases s <;> simp <;> omega
  | finite s m => simp

end proof

end Perennial
