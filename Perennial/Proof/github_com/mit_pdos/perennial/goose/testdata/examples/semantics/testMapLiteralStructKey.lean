/-
The proof of `testMapLiteralStructKey` (a goose semantics test, `maps.go`).
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapLiteralStructKey

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
open github_com.mit_pdos.perennial.goose.testdata.examples.semantics

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.semantics.Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapLiteralStructKey.wp_proof :
    github_com.mit_pdos.perennial.goose.testdata.examples.semantics.testMapLiteralStructKey.spec (GF := GF) (hG := hG) := by
  letI : DecidableEq TwoInts := fun a b =>
    if hx : a.x' = b.x' then
      if hy : a.y' = b.y' then
        isTrue (by cases a; cases b; simp only at hx hy; subst hx hy; rfl)
      else isFalse (fun h => by cases h; exact hy rfl)
    else isFalse (fun h => by cases h; exact hx rfl)
  letI : Pos.Countable TwoInts :=
    countableOfLeftInverse (fun t : TwoInts => (t.x', t.y'))
      (fun p => TwoInts.mk p.1 p.2) (fun _ => rfl)
  haveI : go.IntoValInj TwoInts := ⟨fun a b heq => by
    have getField {f : GoString} (v : TwoInts) (w : w64)
        (h : go.IsGoStepPureDetTagged under (StructFieldGet TwoInts.underlying f) #v (Val #w)) :=
      h.isGoStep_det_internal.isGoStep_pure_det
    have hx := getField a a.x' (TwoInts.TypeAssumptions.get_x a)
    have hx' := getField b b.x' (TwoInts.TypeAssumptions.get_x b)
    rw [heq, hx'] at hx
    have hx_eq : a.x' = b.x' := by
      have h : Val #(a.x') = Val #(b.x') := (congrFun hx (Val #(b.x'))).mp rfl
      exact go.intoVal_inj (Expr.Val.inj h)
    have hy := getField a a.y' (TwoInts.TypeAssumptions.get_y a)
    have hy' := getField b b.y' (TwoInts.TypeAssumptions.get_y b)
    rw [heq, hy'] at hy
    have hy_eq : a.y' = b.y' := by
      have h : Val #(a.y') = Val #(b.y') := (congrFun hy (Val #(b.y'))).mp rfl
      exact go.intoVal_inj (Expr.Val.inj h)
    cases a; cases b; simp only at hx_eq hy_eq; subst hx_eq hy_eq; rfl⟩
  haveI (k : TwoInts) : SafeMapKey (GF := GF) (keys := mapKeys_all TwoInts) TwoInts.ty k :=
    ⟨trivial, fun k' _ s E Φ => by
      iintro HΦ
      rcases k with ⟨x1, y1⟩; rcases k' with ⟨x2, y2⟩
      wp_auto
      by_cases hx : x1 = x2 <;> by_cases hy : y1 = y2
      · subst hx hy; simp only [_root_.decide_true]; wp_auto; iapply HΦ
      · subst hx; wp_auto; rw [_root_.decide_eq_false hy]
        simp only [TwoInts.mk.injEq, _root_.true_and, _root_.decide_eq_false hy]
        iapply HΦ
      · simp only [TwoInts.mk.injEq, hx, _root_.false_and, _root_.decide_false]
        wp_auto; iapply HΦ
      · simp only [TwoInts.mk.injEq, hx, _root_.false_and, _root_.decide_false]
        wp_auto; iapply HΦ,
     fun _ _ _ => by iintro HΦ; wp_auto; iapply HΦ⟩
  intro Φ
  iintro HΦ
  wp_func_call
  wp_call
  wp_auto
  wp_apply (wp_map_make1 (K := TwoInts) (V := w64)) with %m Hm
  wp_apply wp_mapInsert $$ Hm with Hm
  wp_apply wp_mapInsert $$ Hm with Hm
  wp_apply wp_mapInsert $$ Hm with Hm
  wp_apply wp_mapInsert $$ Hm with Hm
  wp_apply (wp_map_lookup1) $$ Hm with Hm
  wp_apply (wp_map_lookup1) $$ Hm with Hm
  wp_apply (wp_map_lookup1) $$ Hm with Hm
  wp_apply (wp_map_lookup1) $$ Hm with Hm
  wp_apply (wp_map_lookup2) $$ Hm with Hm
  iexact HΦ

end proof

end Perennial
