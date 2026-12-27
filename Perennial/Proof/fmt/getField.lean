/-
The proof of `fmt.getField`.
-/
module

public import Perennial.Proof.fmt.ElemLemmas
public import Perennial.Spec.fmt.getField
public import Perennial.Spec.reflect.Value__Field
public import Perennial.Spec.reflect.Value__Kind
public import Perennial.Spec.reflect.Value__IsNil

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

theorem fmt.getField.wp_proof
    (wp_Field : reflect.Value.Field.spec (GF := GF) (hG := hG))
    (wp_Kind : reflect.Value.Kind.spec (GF := GF) (hG := hG))
    (wp_IsNil : reflect.Value.IsNil.spec (GF := GF) (hG := hG))
    (wp_Elem : reflect.Value.Elem.spec (GF := GF) (hG := hG)) :
    fmt.getField.spec (GF := GF) (hG := hG) := by
  intro S fs _ _ V _ _ fd ex v q i X t R dq htyp hptr hk h128 hq hfs hi hfd hblank hex hseen h
  haveI := h.notLayoutModelled
  haveI := X.intoValTyped
  obtain ⟨k, hkind⟩ := h.kind
  have hkl := reflect.kindOf_lt hkind
  obtain ⟨b1, b2, b3, -⟩ := reflect.fieldFlag_bits v.flag' fd ex k hkl
  have b4 := fieldFlag_ro v.flag' fd ex k hkl
  have b5 : reflect.fieldFlag v.flag' fd ex k &&& W64 128 ≠ W64 0 := by
    rw [show (W64 128 : w64) = W64 384 &&& W64 128 by decide, ← BitVec.and_assoc, b3,
      BitVec.and_assoc]
    exact h128
  wp_start as Hq
  wp_auto
  wp_apply (wp_Field (S := S) (V := V) fd k ex v q i htyp hptr hk h128 hq hfs hi hfd hblank hex
    hseen hkind)
  wp_apply wp_Kind
  simp only [b1]
  by_cases hk20 : k = 20
  · subst hk20
    have hin := reflect.isInterface_of_kind hkind
    obtain ⟨⟨elems, hu⟩, hc⟩ := h.iface_cases hin
    haveI : go.fieldDeclType fd ↓u go.InterfaceType elems := ⟨hu⟩
    wp_auto
    rcases hc with ⟨rfl, hx⟩ | ⟨T', X', n, d, t', rfl, hx, hni, hd, h'⟩
    · wp_apply (wp_IsNil.2.2.2.2 _ (T := go.fieldDeclType fd) _ dq X.x interface.nil hx rfl b1)
        $$ [$Hq] as Hq
      iapply HΦ
      isplitr
      · ipureintro; exact ⟨by rw [b4]; exact h, rfl, Nat.le_refl _⟩
      iapply reflect.Value.holds_var rfl hkind b1 b2 b5 rfl $$ Hq
    · wp_apply (wp_IsNil.2.2.2.2 _ (T := go.fieldDeclType fd) _ dq X.x _ hx rfl b1)
        $$ [$Hq] as Hq
      wp_apply (wp_Elem_iface wp_Elem _ (T := go.fieldDeclType fd) _ dq X.x X' n d t' R hx hni hd
        h' rfl b1) $$ [$Hq] as %w ⟨%hw, Hq, Hw⟩
      iapply HΦ $$ %w %T' %X' %t' %(DFrac.own 1)
      iframe Hw
      isplitr
      · ipureintro
        refine ⟨?_, by simp only [Tree.text], by simp⟩
        rw [hw.1, ← reflect.flagRo_bits, b4]
        exact h'
      iintro -
      iexact Hq
  · have hne : W64 k ≠ W64 20 := by
      have : ∀ k : Nat, k < 27 → k ≠ 20 → W64 k ≠ W64 20 := by decide
      exact this k hkl hk20
    rw [decide_eq_false hne]
    wp_auto
    iapply HΦ
    isplitr
    · ipureintro; exact ⟨by rw [b4]; exact h, rfl, Nat.le_refl _⟩
    iapply reflect.Value.holds_var rfl hkind b1 b2 b5 rfl $$ Hq

end proof

end Perennial
