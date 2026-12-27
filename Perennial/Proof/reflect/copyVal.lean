/-
The proof of `reflect.copyVal`.
-/
module

public import Perennial.Spec.reflect.copyVal
public import Perennial.Spec.reflect.isDirectIface
public import Perennial.Spec.internal.reflectcore.Load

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

theorem reflect.copyVal.wp_proof
    (wp_isDirectIface : reflect.isDirectIface.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG)) :
    reflect.copyVal.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ T _ _ k n d ro p x hk hd hro
  have hkl := reflect.kindOf_lt hk
  have hb : ∀ k : Nat, k < 27 → ∀ ro : w64, ro = W64 0 ∨ ro = W64 32 →
      (ro ||| W64 k) &&& W64 31 = W64 k ∧ (ro ||| W64 k) &&& W64 512 = W64 0 ∧
      (ro ||| W64 k) &&& W64 128 = W64 0 ∧ (ro ||| W64 k) &&& W64 352 = ro ∧
      (ro ||| W64 k ||| W64 128) &&& W64 31 = W64 k ∧
      (ro ||| W64 k ||| W64 128) &&& W64 512 = W64 0 ∧
      (ro ||| W64 k ||| W64 128) &&& W64 128 ≠ W64 0 ∧
      (ro ||| W64 k ||| W64 128) &&& W64 352 = ro := by
    intro k hk ro hro
    rcases hro with rfl | rfl <;> revert k <;> decide
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hb k hkl ro hro
  wp_start as Hp
  wp_auto
  unfold go.tok
  wp_apply wp_isDirectIface n T null d hd
  cases d
  · wp_auto
    iapply HΦ
    unfold Value.holds
    isplitl
    · isplitl []
      · ipureintro; exact ⟨rfl, ⟨k, hk, b5⟩, b6⟩
      iright; iexists p; iframe Hp; ipureintro; exact ⟨b7, rfl⟩
    · ipureintro; exact b8
  · haveI : T ↓u _root_.Perennial.underlying T := ⟨rfl⟩
    obtain ⟨hi, hn⟩ := reflect.not_interface_of_direct hd
    wp_auto
    wp_apply wp_Load.1 (T := T) p (DFrac.own 1) x hi hn $$ [$Hp] as Hp
    iapply HΦ
    unfold Value.holds
    isplitl
    · isplitl []
      · ipureintro; exact ⟨rfl, ⟨k, hk, b1⟩, b2⟩
      ileft; ipureintro; exact ⟨⟨n, hd⟩, b3, rfl⟩
    · ipureintro; exact b4

end proof

end Perennial
