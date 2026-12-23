/-
The proof of `internal.strconv.trimZeros`.
-/
module

public import Perennial.Spec.internal.strconv.trimZeros
public import Perennial.Spec.math.bits.RotateLeft64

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

theorem internal.strconv.trimZeros.wp_proof
    (wp_RotateLeft64 : math.bits.RotateLeft64.spec (GF := GF) (hG := hG)) :
    internal.strconv.trimZeros.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  wp_auto
  icases array_acc (V := Unit) assert_ptr (sint.Z (W64 0)) (DFrac.own 1) 1 _ () (by decide) (by rfl)
    $$ assert with ⟨He, Hc⟩
  wp_auto
  wp_apply wp_RotateLeft64
  ihave IH : iprop(∃ (x p d : w64), "x" ∷ x_ptr ↦ x ∗ "p" ∷ p_ptr ↦ p ∗ "d" ∷ d_ptr ↦ d) $$ [x p d]
  · iexists _, _, _
    iframe
  wp_for IH
  wp_if_destruct
  · wp_for_post
    wp_apply wp_RotateLeft64
    iframe
    iexists _, _, _
    iframe
  · wp_apply wp_RotateLeft64
    wp_join iprop(∃ (x p : w64), "x" ∷ x_ptr ↦ x ∗ "p" ∷ p_ptr ↦ p) with [x p d] as ⟨%x1, %p1, x, p⟩
    wp_apply wp_RotateLeft64
    wp_join iprop(∃ (x p : w64), "x" ∷ x_ptr ↦ x ∗ "p" ∷ p_ptr ↦ p) with [x p d] as ⟨%x2, %p2, x, p⟩
    wp_apply wp_RotateLeft64
    wp_join iprop(∃ (x p : w64), "x" ∷ x_ptr ↦ x ∗ "p" ∷ p_ptr ↦ p) with [x p d] as ⟨%x3, %p3, x, p⟩
    wp_end

end proof

end Perennial
