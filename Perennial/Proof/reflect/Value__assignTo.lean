/-
The proof of `reflect.Value.assignTo`.
-/
module

public import Perennial.Spec.reflect.Value__assignTo
public import Perennial.Spec.reflect.directlyAssignable
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Proof.internal.reflectlite.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem reflect.Value.assignTo.wp_proof
    (wp_directlyAssignable : reflect.directlyAssignable.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG)) :
    reflect.Value.assignTo.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro T uT _ _ kT xv ctx target hkT hid htyp hf
  have hlt := reflect.kindOf_lt hkT
  have hm : ∀ k : Nat, k < 27 →
      W64 k &&& W64 512 = W64 0 ∧ (W64 k ||| W64 128) &&& W64 512 = W64 0 := by
    decide
  have hm' : xv.flag' &&& W64 512 = W64 0 := by
    rcases hf with h | h <;> rw [h]
    · exact (hm kT hlt).1
    · exact (hm kT hlt).2
  wp_start as #Hinit
  try wp_auto
  try simp only [hm', decide_true, decide_false, Bool.not_true, Bool.not_false]
  try wp_auto
  wp_meths
  rw [htyp]
  wp_apply wp_directlyAssignable T hid
  try wp_auto
  wp_meths
  have hb := internal.reflectlite.flag_bits kT hlt (internal.reflectlite.kindOf_pos hkT)
  have hro : xv.flag' &&& W64 96 = W64 0 := by
    rcases hf with h | h
    · rw [h]; exact hb.2.2.2.2.2.2.1
    · rw [h]; exact hb.2.2.2.2.2.2.2.1
  try simp only [hro, decide_true, Bool.not_true, Bool.not_false]
  try wp_auto
  try unfold go.tok
  wp_apply wp_TypeKind kT null hkT
  iapply HΦ
  ipureintro
  rcases hf with hf | hf
  · rw [hf]; exact (internal.reflectlite.assign_flag_bits kT hlt).1
  · rw [hf]; exact (internal.reflectlite.assign_flag_bits kT hlt).2

end proof

end Perennial
