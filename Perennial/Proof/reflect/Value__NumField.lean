/-
The proof of `reflect.Value.NumField`.
-/
module

public import Perennial.Spec.reflect.Value__NumField
public import Perennial.Spec.internal.reflectcore.TypeNumField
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

theorem reflect.Value.NumField.wp_proof
    (wp_TypeNumField : internal.reflectcore.TypeNumField.spec (GF := GF) (hG := hG)) :
    reflect.Value.NumField.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro S fs _ _ v htyp hk
  wp_start
  wp_auto
  wp_meth1
  unfold reflect.Struct
  wp_auto
  simp only [hk]
  wp_auto
  wp_meth1
  rw [htyp]
  unfold go.tok
  wp_apply wp_TypeNumField S null #(W64 fs.length)
    (by simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled])
  iapply HΦ
  itrivial

end proof

end Perennial
