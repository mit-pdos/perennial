/-
The proof of `reflect.Value.Elem`.
-/
module

public import Perennial.Spec.reflect.Value__Elem
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.internal.reflectcore.EqNilAt
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.Load
public import Perennial.Spec.reflect.unpackEface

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

theorem reflect.Value.Elem.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_EqNilAt : internal.reflectcore.EqNilAt.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_unpackEface : reflect.unpackEface.spec (GF := GF) (hG := hG)) :
    reflect.Value.Elem.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v T _ k l hk htyp hptr hkind hi
    wp_start as #Hinit
    wp_auto
    wp_apply wp_flag_kind
    rw [hkind]
    wp_auto
    simp only [hi, decide_true, Bool.not_true]
    wp_auto
    rw [hptr]
    wp_apply wp_EqNilAt.1 (t := go.PointerType T) l
    wp_if_destruct
    · iapply HΦ
      itrivial
    · haveI : T ↓u (_root_.Perennial.underlying T) := ⟨rfl⟩
      wp_method_call; wp_call
      wp_auto
      rw [htyp]
      have he : go.typeQuery .elem (go.PointerType T) 0 = some #(go.tok T) := by
        simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
      unfold go.tok at he ⊢
      wp_apply wp_TypeElem (go.PointerType T) null _ he
      wp_apply wp_TypeKind k null hk
      wp_apply wp_PtrTok
      unfold go.tok
      wp_apply wp_ConvertAt.1 (t := go.PointerType T) (u := go.PointerType T) l l null rfl rfl
        (go.convertExposed_pointer T) (go.convertExposed_pointer T)
      rw [ite_eq_right Hif]
      iapply HΦ
      itrivial
  · intro v Y _ _ T elems _ _ q dq y hy hptr hkind
    wp_start as Hq
    wp_auto
    wp_apply wp_flag_kind
    rw [hkind]
    wp_auto
    wp_func_call; wp_call
    wp_auto
    rw [hptr]
    wp_apply wp_Load.2 (T := T) q dq y _ hy $$ [$Hq] as Hq
    wp_func_call; wp_call
    wp_auto
    iapply HΦ
    iexact Hq
  · intro v Y _ _ T elems _ _ t u _ k n w q dq y hy hk hd hptr hkind
    wp_start as Hq
    wp_auto
    wp_apply wp_flag_kind
    rw [hkind]
    wp_auto
    wp_func_call; wp_call
    wp_auto
    rw [hptr]
    wp_apply wp_Load.2 (T := T) q dq y _ hy $$ [$Hq] as Hq
    wp_apply wp_unpackEface.1 k n w hk hd
    rw [decide_eq_false (kindFlag_ne_zero k (kindOf_pos hk) (kindOf_lt hk)).1]
    simp only [Bool.not_false]
    wp_auto
    wp_method_call; wp_call
    wp_auto
    by_cases hro : v.flag' &&& W64 96 = W64 0
    · rw [flagRo_of_exported hro]
      simp only [hro, _root_.decide_true, Bool.not_true]
      wp_auto
      iapply HΦ
      iframe
    · rw [flagRo_of_ro hro]
      simp only [hro, decide_false, Bool.not_false]
      unfold flagStickyRO
      wp_auto
      iapply HΦ
      iframe
  · intro v Y _ _ T elems _ _ V _ _ t u _ _ k n x q dq y hy hk hd hi hptr hkind
    wp_start as Hq
    wp_auto
    wp_apply wp_flag_kind
    rw [hkind]
    wp_auto
    wp_func_call; wp_call
    wp_auto
    rw [hptr]
    wp_apply wp_Load.2 (T := T) q dq y _ hy $$ [$Hq] as Hq
    wp_apply wp_unpackEface.2 k n x hk hd hi as %p Hp
    rw [decide_eq_false (kindFlag_ne_zero k (kindOf_pos hk) (kindOf_lt hk)).2]
    simp only [Bool.not_false]
    wp_auto
    wp_method_call; wp_call
    wp_auto
    by_cases hro : v.flag' &&& W64 96 = W64 0
    · rw [flagRo_of_exported hro]
      simp only [hro, _root_.decide_true, Bool.not_true]
      wp_auto
      iapply HΦ
      iframe
    · rw [flagRo_of_ro hro]
      simp only [hro, decide_false, Bool.not_false]
      unfold flagStickyRO
      wp_auto
      iapply HΦ
      iframe

end proof

end Perennial
