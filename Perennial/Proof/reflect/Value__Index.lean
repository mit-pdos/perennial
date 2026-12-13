/-
The proof of `reflect.Value.Index`.
-/
module

public import Perennial.Spec.reflect.Value__Index
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.internal.reflectcore.TypeElem
public import Perennial.Spec.internal.reflectcore.TypeKind
public import Perennial.Spec.internal.reflectcore.TypeUnderlying
public import Perennial.Spec.internal.reflectcore.PtrTok
public import Perennial.Spec.internal.reflectcore.ConvertAt
public import Perennial.Spec.internal.reflectcore.SliceLen
public import Perennial.Spec.internal.reflectcore.SliceIndex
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

theorem reflect.Value.Index.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_TypeElem : internal.reflectcore.TypeElem.spec (GF := GF) (hG := hG))
    (wp_TypeKind : internal.reflectcore.TypeKind.spec (GF := GF) (hG := hG))
    (wp_TypeUnderlying : internal.reflectcore.TypeUnderlying.spec (GF := GF) (hG := hG))
    (wp_PtrTok : internal.reflectcore.PtrTok.spec (GF := GF) (hG := hG))
    (wp_ConvertAt : internal.reflectcore.ConvertAt.spec (GF := GF) (hG := hG))
    (wp_SliceLen : internal.reflectcore.SliceLen.spec (GF := GF) (hG := hG))
    (wp_SliceIndex : internal.reflectcore.SliceIndex.spec (GF := GF) (hG := hG)) :
    reflect.Value.Index.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ S E uE _ _ _ _ _ kE v q dq s i hkE htyp hptr hk hro hi hlt
  have hU : _root_.Perennial.underlying S = go.SliceType E := go.is_underlying
  have hkl := reflect.kindOf_lt hkE
  wp_start as Hq
  try wp_auto
  iterate 3 ((try wp_meth1); (try dsimp only); (try simp only [hk]); (try wp_auto); (try wp_apply wp_flag_kind); (try simp only [hk]); (try wp_auto))
  wp_meth1
  rw [htyp]
  have he : go.typeQuery .elem S 0 = some #(go.tok E) := by
    simp [go.typeQuery, go.is_underlying, go.NotLayoutModelled.not_layout_modelled]
  unfold go.tok at he ⊢
  wp_apply wp_TypeElem S null _ he
  wp_meth1
  wp_meth1
  wp_meth1
  wp_meth1
  rw [htyp]
  unfold go.tok
  wp_apply wp_TypeUnderlying S null
  rw [hU]
  unfold go.tok
  wp_apply wp_PtrTok
  rw [hptr]
  unfold go.tok
  wp_apply wp_ConvertAt.1 (t := go.PointerType S) (u := go.PointerType (go.SliceType E)) q q null
    rfl rfl (go.convertExposed_pointer S) (go.convertExposed_pointer (go.SliceType E))
  try wp_auto
  wp_apply wp_SliceLen E #null q dq s $$ [$Hq] as Hq
  have hlen : ¬ (uint.Z s.len ≤ uint.Z i) := by
    have : sint.Z s.len ≥ 0 := by omega
    word
  simp only [hlen, decide_false]
  try wp_auto
  wp_apply wp_SliceIndex (V := V) #null q dq s i hi hlt $$ [$Hq] as Hq
  try wp_auto
  iterate 3 ((try wp_meth1); (try dsimp only); (try simp only [hro, decide_true, Bool.not_true, Bool.not_false]); (try wp_auto))
  wp_apply wp_TypeKind kE null hkE
  have hfl : ∀ k : Nat, k < 27 →
      W64 256 ||| W64 128 ||| W64 0 ||| W64 k = W64 k ||| W64 128 ||| W64 256 := by decide
  try wp_auto
  try rw [hfl kE hkl]
  iapply HΦ
  iexact Hq

end proof

end Perennial
