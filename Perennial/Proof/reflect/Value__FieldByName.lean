/-
The proof of `reflect.Value.FieldByName`.
-/
module

public import Perennial.Spec.reflect.Value__FieldByName
public import Perennial.Spec.reflect.Value__FieldByIndex
public import Perennial.Spec.reflect.rtype__FieldByName
public import Perennial.Spec.reflect.toRType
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

theorem reflect.Value.FieldByName.wp_proof
    (wp_toRType : reflect.toRType.spec (GF := GF) (hG := hG))
    (wp_rtype_FieldByName : reflect.rtype.FieldByName.spec (GF := GF) (hG := hG))
    (wp_FieldByIndex : reflect.Value.FieldByIndex.spec (GF := GF) (hG := hG)) :
    reflect.Value.FieldByName.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  constructor
  · intro S fs _ _ V _ _ fd _ k ex v q i htyp hptr hk h128 hq hfs hi hfd hblank hne hfirst hex hseen hkind
    have hname : go.fieldNameOf fd = go.fieldDeclName fd := by simp [go.fieldNameOf, hblank]
    wp_start as #Hinit
    wp_auto
    wp_meth1
    unfold reflect.Struct
    wp_auto
    simp only [hk]
    wp_auto
    wp_meth1
    rw [htyp]
    wp_apply wp_toRType
    rw [← hname, show go.tok S = interface.mkOk (go.PointerType S) #null from rfl]
    wp_apply wp_rtype_FieldByName.1 (S := S) (fs := fs) fd ex null i hfs hi hfd (by rw [hname]; exact hne)
      (by rw [hname]; exact hfirst) (by rw [hname]; exact hex) as %f ⟨-, Hidx⟩
    ihave ⟨%dq, Hidx⟩ : (∃ dq : DFrac, f.Index' ↦*{dq} [i] : IProp GF) $$ [Hidx]
    · split
      · iexists DFrac.discard; iexact Hidx
      · iexists DFrac.own 1; iexact Hidx
    wp_apply wp_FieldByIndex (V := V) fd k ex v q i f.Index' dq htyp hptr hk h128 hq hfs hi hfd hblank
      hex hseen hkind $$ [$Hidx] as -
    rw [hname]
    iapply HΦ
    itrivial
  · intro S fs _ _ v name htyp hk hfs habs
    wp_start as #Hinit
    wp_auto
    wp_meth1
    unfold reflect.Struct
    wp_auto
    simp only [hk]
    wp_auto
    wp_meth1
    rw [htyp]
    wp_apply wp_toRType
    rw [show go.tok S = interface.mkOk (go.PointerType S) #null from rfl]
    wp_apply wp_rtype_FieldByName.2 (S := S) (fs := fs) null name hfs habs
    iapply HΦ
    itrivial

end proof

end Perennial
