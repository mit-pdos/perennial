/-
The proof of `internal.bytealg.IndexByte`.
-/
module

public import Perennial.Spec.internal.bytealg.IndexByte

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.bytealg.Assumptions]

theorem internal.bytealg.IndexByte.wp_proof :
    internal.bytealg.IndexByte.spec (GF := GF) (hG := hG) := by
  intro s dq bs c
  wp_start as Hs
  wp_auto
  ihave %Hlen := ownSlice_len $$ Hs
  rename_i k_ptr
  irename : (k_ptr ↦ zero_val w64 : IProp GF) => k
  ihave HI : (∃ (j : Nat) (xv : w8) (kv : w64), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "k" ∷ k_ptr ↦ kv ∗
      "x" ∷ x_ptr ↦ xv ∗ "Hs" ∷ s ↦*{dq} bs ∗
      "%Hj" ∷ ⌜j ≤ bs.length ∧ ∀ k < j, bs[k]? ≠ some c⌝ : IProp GF) $$ [i k x Hs]
  · iexists 0, _, _
    iframe
    ipureintro; exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  wp_for HI
  wp_if_destruct
  · -- `i < len(b)`
    have Hjl : j < bs.length := by have := Hj.1; clear Hj; revert Hif; word
    have Hk : (sint.Z (W64 (j : Int))).toNat = j := by clear Hj; word
    have Hk0 : 0 ≤ sint.Z (W64 (j : Int)) := by clear Hj; word
    obtain ⟨b, Hb⟩ : ∃ b, bs[j]? = some b := ⟨_, List.getElem?_eq_getElem Hjl⟩
    simp only [show 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z s.len from
      ⟨Hk0, Hif⟩, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index s (sint.Z (W64 (j : Int))) bs dq b Hk0 $$ [Hs] with Hs
    · iframe; ipureintro; rw [Hk]; exact Hb
    wp_if_destruct
    · -- found
      wp_for_post
      rw [internal.bytealg.indexByte_eq_of bs c j (by rw [Hb, ‹b = c›]) Hj.2]
      iapply HΦ
      iexact Hs
    · wp_for_post
      iframe
      iexists j + 1, _, _
      iframe
      isplitl
      · rw [show W64 (((j + 1 : Nat) : Int)) = W64 (j : Int) + W64 1 by word]
        iexact i
      ipureintro
      refine ⟨by omega, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact Hj.2 k hk
      · rw [Hb]; intro h; exact ‹¬b = c› (Option.some.inj h)
  · -- `i = len(b)`
    have Hjl : j = bs.length := by have := Hj.1; clear Hj; revert Hif; word
    rw [internal.bytealg.indexByte_eq_neg bs c (fun k => by
      rcases Nat.lt_or_ge k bs.length with hk | hk
      · exact Hj.2 k (by omega)
      · simp [List.getElem?_eq_none hk])]
    iapply HΦ
    iexact Hs

end proof

end Perennial
