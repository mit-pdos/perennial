/-
The proof of `reflect.Value.Addr`.
-/
module

public import Perennial.Spec.reflect.Value__Addr
public import Perennial.Spec.internal.reflectcore.PtrTok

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

theorem reflect.Value.Addr.wp_proof
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG)) :
    reflect.Value.Addr.spec (GF := GF) (hG := hG) := fun {T} v htyp haddr => by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  wp_start as #Hinit
  wp_auto
  rw [show decide (v.flag' &&& W64 256 = W64 0) = false from decide_eq_false haddr]
  wp_auto
  wp_method_call; wp_call
  wp_auto
  wp_method_call; wp_call
  wp_auto
  rw [htyp]
  unfold go.tok
  wp_apply wp_PtrTok
  try wp_auto
  unfold go.tok
  iapply HΦ
  itrivial

end proof

end Perennial
