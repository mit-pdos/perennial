/-
The proof of `reflect.newStaticInts`.
-/
module

public import Perennial.Spec.reflect.newStaticInts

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

theorem reflect.newStaticInts.wp_proof :
    reflect.newStaticInts.spec (GF := GF) (hG := hG) := by
  wp_start
  wp_auto
  wp_apply wp_slice_make2 (V := w64) (t := go.int) (W64 256) $$ [] as %sl ⟨Hs, -⟩
  · ipureintro; decide
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  have hl : sint.Z sl.len = 256 := by
    have h := Hlen.1
    rw [List.length_replicate] at h
    word
  -- the elements before `i` are written
  ihave HI : (∃ (j : w64) (ys : List w64),
      "i" ∷ i_ptr ↦ j ∗ "Hs" ∷ sl ↦* ys ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 256 ∧ ys.length = 256 ∧
        ∀ k : Nat, (k : Int) < sint.Z j → ys[k]? = some (W64 k)⌝ : IProp GF) $$ [i Hs]
  · iexists W64 0, _
    iframe
    ipureintro
    refine ⟨by decide, by decide, List.length_replicate, ?_⟩
    intro k hk
    exact absurd hk (by rw [show sint.Z (W64 0) = 0 by decide]; omega)
  wp_for HI
  obtain ⟨hj0, hj1, hylen, hys⟩ := Hj
  cleanup_bool_decide
  wp_if_destruct
  · have hjl : sint.Z j < sint.Z sl.len := Hif
    rw [ite_eq_left ⟨hj0, hjl⟩]
    wp_apply wp_store_slice_index sl (sint.Z j) ys _ $$ [Hs] as Hs
    · iframe; ipureintro; omega
    wp_for_post
    iframe
    iexists j + W64 1, _
    iframe
    ipureintro
    have hj' : sint.Z (j + W64 1) = sint.Z j + 1 := by word
    refine ⟨by omega, by omega, by rw [List.length_set]; exact hylen, ?_⟩
    intro k hk
    by_cases hkj : k = (sint.Z j).toNat
    · subst hkj
      rw [List.getElem?_set_self (by omega)]
      congr 1; word
    · rw [List.getElem?_set_ne (fun h => hkj h.symm)]
      exact hys k (by omega)
  · have hge : ¬ sint.Z j < sint.Z sl.len := Hif
    iapply HΦ
    have hv : ys = reflect.staticIntsVal := by
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 256
      · rw [hys k (by omega)]
        simp [reflect.staticIntsVal, hk]
      · rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by simp [reflect.staticIntsVal]; omega)]
    rw [← hv]
    iexact Hs

end proof

end Perennial
