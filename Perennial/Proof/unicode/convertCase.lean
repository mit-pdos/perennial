/-
The proof of `unicode.convertCase`.
-/
module

public import Perennial.Spec.unicode.convertCase

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

theorem unicode.convertCase.wp_proof :
    unicode.convertCase.spec (GF := GF) (hG := hG) := fun c r p cr => by
  wp_start as ⟨#Hp, %Hc⟩
  obtain ⟨lo, hi', ⟨ds⟩⟩ := cr
  icases (unicode.CaseRange.CaseRange_access_load_Delta p ⟨lo, hi', ⟨ds⟩⟩ DFrac.discard).access_strict
    $$ Hp with ⟨#Hd, -⟩
  ihave %Hlen := array_len _ _ _ _ $$ Hd
  have hds : ds.length = 3 := by omega
  wp_auto
  rw [ite_eq_left (by omega)]
  have hi : (sint.Z c).toNat < ds.length := by omega
  icases array_acc (V := w32) _ (sint.Z c) _ 3 ⟨ds⟩ ds[(sint.Z c).toNat] (by omega)
    (List.getElem?_eq_getElem hi) $$ Hd with ⟨#He, -⟩
  icases (unicode.CaseRange.CaseRange_access_load_Lo p ⟨lo, hi', ⟨ds⟩⟩ DFrac.discard).access_strict
    $$ Hp with ⟨#HLo, -⟩
  have hdelta : (unicode.CaseRange.toT ⟨lo, hi', ⟨ds⟩⟩).delta c = ds[(sint.Z c).toNat] := by
    obtain ⟨d0, d1, d2, rfl⟩ : ∃ d0 d1 d2, ds = [d0, d1, d2] := by
      match ds, hds with
      | [d0, d1, d2], _ => exact ⟨d0, d1, d2, rfl⟩
    simp only [unicode.CaseRangeT.delta, unicode.CaseRange.toT]
    rcases (show sint.Z c = 0 ∨ sint.Z c = 1 ∨ sint.Z c = 2 by omega) with h | h | h <;>
      simp [h]
  wp_auto
  wp_if_destruct
  · have h : unicode.convertCaseOf c r (unicode.CaseRange.toT ⟨lo, hi', ⟨ds⟩⟩) =
        lo + (((r - lo) &&& ~~~(W32 1)) ||| W32 (sint.Z (c &&& W64 1))) := by
      unfold unicode.convertCaseOf; rw [hdelta, ite_eq_left (by word)]; rfl
    rw [h]; iapply HΦ; itrivial
  · have h : unicode.convertCaseOf c r (unicode.CaseRange.toT ⟨lo, hi', ⟨ds⟩⟩) =
        r + ds[(sint.Z c).toNat] := by
      unfold unicode.convertCaseOf; rw [hdelta, ite_eq_right (by word)]
    rw [h]; iapply HΦ; itrivial

end proof

end Perennial
