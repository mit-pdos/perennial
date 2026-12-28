/-
The proof of `reflect.Value.assignTo`.
-/
module

public import Perennial.Spec.reflect.Value__assignTo
public import Perennial.Spec.reflect.directlyAssignable
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Proof.reflect.Holds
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
  intro T uT _ _ kT xv ctx target hkT hid htyp hm' hro
  have hlt := reflect.kindOf_lt hkT
  wp_start as #Hinit
  try wp_auto
  try simp only [hm', decide_true, decide_false, Bool.not_true, Bool.not_false]
  try wp_auto
  wp_meths
  rw [htyp]
  wp_apply wp_directlyAssignable.1 T hid
  try wp_auto
  wp_meths
  try simp only [hro, decide_true, Bool.not_true, Bool.not_false]
  try wp_auto
  try unfold go.tok
  wp_apply wp_TypeKind kT null hkT
  iapply HΦ
  ipureintro
  have hb : ∀ k : Nat, k < 27 → W64 k &&& W64 128 = W64 0 := by decide
  rw [reflect.and_or_or_and, hb kT hlt,
    show (W64 256 ||| W64 128 : w64) &&& W64 128 = W64 128 by decide,
    show (W64 0 : w64) &&& W64 128 = W64 0 by decide]
  simp

end proof

end Perennial
