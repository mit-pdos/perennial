/-
The proof of `math/big.nat.norm`.
-/
module

public import Perennial.Spec.math.big.nat__norm

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.nat.norm.wp_proof :
    math.big.nat.norm.spec (GF := GF) (hG := hG) := fun s ws dq => by
  wp_start as Hs
  ihave %hl := ownSlice_len $$ Hs
  ihave %hw := ownSlice_wf $$ Hs
  wp_auto
  ihave HI : (∃ (j : w64), "i" ∷ i_ptr ↦ j ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z s.len ∧
        natValue (ws.take (sint.nat j)) = natValue ws⌝ : IProp GF) $$ [i]
  · iexists s.len
    iframe
    ipureintro
    rw [← hl.1, List.take_length]
    exact ⟨hl.2, Int.le_refl _, rfl⟩
  wp_for HI
  wp_if_destruct
  have hb : 0 ≤ sint.Z (j - W64 1) ∧ sint.Z (j - W64 1) < sint.Z s.len := by word
  have hk : (sint.Z (j - W64 1)).toNat < ws.length := by rw [hl.1]; word
  obtain ⟨v, hv⟩ : ∃ v, ws[(sint.Z (j - W64 1)).toNat]? = some v :=
    ⟨_, List.getElem?_eq_getElem hk⟩
  rw [ite_eq_left hb]
  wp_apply wp_load_slice_index s (sint.Z (j - W64 1)) ws _ v hb.1 $$ [Hs] as Hs
  · iframe; ipureintro; exact hv
  have hs : ws.take (sint.nat j) = ws.take (sint.nat (j - W64 1)) ++ [v] := by
    rw [show sint.nat j = (sint.Z (j - W64 1)).toNat + 1 by word,
      List.take_succ_eq_append_getElem hk]
    rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hv
    rw [hv]
  rw [if_decide_bool_eq_true]
  by_cases he : v = W64 0
  · simp only [decide_eq_true he, ↓reduceIte]
    wp_auto
    wp_for_post
    iframe
    iexists (j - W64 1)
    iframe
    ipureintro
    have hz : ∀ u : List w64, natValue (u ++ [W64 0]) = natValue u := by
      intro u
      induction u with
      | nil => rfl
      | cons b u ih => simp only [List.cons_append, natValue, ih]
    exact ⟨hb.1, Int.le_of_lt hb.2, by rw [← Hj.2.2, hs, he, hz]⟩
  simp only [decide_eq_false he, Bool.false_eq_true, _root_.decide_true, ↓reduceIte]
  wp_auto
  all_goals
    have hn : natNormalized (ws.take (sint.nat j)) := by
      first
      | rw [hs, natNormalized, List.getLast?_concat]
        exact fun h => he (Option.some.inj h)
      | simp [show sint.nat j = 0 by word, natNormalized]
    rw [ite_eq_left (by word)]
    wp_auto
    iapply HΦ
    iframe
    ipureintro
    rw [(slice_prefix_len (V := w64) s j).1]
    exact ⟨rfl, Hj.1, Hj.2.1, hn, Hj.2.2⟩

end proof

end Perennial
