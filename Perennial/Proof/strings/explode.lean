/-
The proof of `strings.explode`.
-/
module

public import Perennial.Spec.strings.explode
public import Perennial.Spec.unicode.utf8.RuneCountInString
public import Perennial.Spec.unicode.utf8.DecodeRuneInString
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

private theorem sint_nat_eq (x : w64) : sint.nat x = (sint.Z x).toNat := rfl

/-- `omega`, relating `sint.nat x` to `sint.Z x`. -/
local macro "zomega" : tactic => `(tactic| ((try simp only [sint_nat_eq] at *); omega))

theorem strings.explode.wp_proof
    (wp_RuneCountInString : unicode.utf8.RuneCountInString.spec (GF := GF) (hG := hG))
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG)) :
    strings.explode.spec (GF := GF) (hG := hG) := by
  intro s n
  wp_start as #Hinit
  wp_auto
  wp_apply wp_RuneCountInString as %hrl
  have h0 : sint.Z (W64 0) = 0 := rfl
  have hR : sint.Z (W64 ((go.runes s).length : Int)) = (go.runes s).length := by word
  have hNl : ∀ M : w64, M = W64 ((go.runes s).length : Int) →
      ¬ (0 ≤ sint.Z n ∧ sint.Z n ≤ (go.runes s).length) → 0 ≤ sint.Z M ∧
      strings.explodeCut (sint.nat M) s = strings.explodePieces s (sint.Z n) := by
    intro M hM h; subst hM
    refine ⟨by zomega, ?_⟩
    unfold strings.explodePieces
    rw [ite_eq_right h]; congr 1; zomega
  -- the number `N` of pieces: the number of runes, or `n` if it is not negative and smaller
  wp_if_destruct
  focus
    have hN := hNl _ rfl (by zomega)
    generalize W64 ((go.runes s).length : Int) = N at hN ⊢
  rotate_left
  focus
    wp_if_destruct
    focus
      have hN := hNl _ rfl (by zomega)
      generalize W64 ((go.runes s).length : Int) = N at hN ⊢
    rotate_left
    focus
      have hN : 0 ≤ sint.Z n ∧ strings.explodeCut (sint.nat n) s =
          strings.explodePieces s (sint.Z n) := by
        refine ⟨by zomega, ?_⟩
        unfold strings.explodePieces
        rw [ite_eq_left ⟨by zomega, by zomega⟩]
      generalize hNn : n = N at hN
  all_goals
    obtain ⟨hN1, hN2⟩ := hN
    wp_apply wp_slice_make2 (V := GoString) $$ [] as %a ⟨Ha, Hacap⟩
    · ipureintro; zomega
    ihave %Hal := ownSlice_len _ _ _ $$ Ha
    rw [List.length_replicate] at Hal
    have hNm : sint.Z (N - W64 1) = sint.Z N - 1 := by word
    ihave IH : iprop(∃ (i : w64) (t : GoString) (fs : List GoString),
        "i" ∷ i_ptr ↦ i ∗ "s" ∷ s_ptr ↦ t ∗
        "Ha" ∷ a ↦* (fs ++ List.replicate (sint.nat N - fs.length) (zero_val GoString)) ∗
        "%Hi" ∷ ⌜sint.Z i = fs.length ∧ fs.length ≤ sint.nat N - 1⌝ ∗
        "%Hcut" ∷ ⌜strings.explodeCut (sint.nat N) s =
          fs ++ strings.explodeCut (sint.nat N - fs.length) t⌝) $$ [i s Ha]
    · iexists _, s, []
      simp only [List.nil_append, List.length_nil, Nat.sub_zero]
      iframe
      ipureintro; refine ⟨⟨by trivial, by zomega⟩, by trivial⟩
    wp_for IH
    obtain ⟨Hi1, Hi2⟩ := Hi
    by_cases hlt : sint.Z i < sint.Z (N - W64 1)
    · -- one more rune
      rw [decide_eq_true hlt, ite_eq_left (by simp)]
      wp_auto
      wp_apply wp_DecodeRuneInString as %r %size ⟨%Hw, -, %Hd⟩
      have hsz : 0 ≤ sint.Z size ∧ sint.Z size ≤ t.length ∧
          t.take (sint.nat size) = t.take (go.decodeRune t 0).2 ∧
          t.drop (sint.nat size) = t.drop (go.decodeRune t 0).2 := by
        rcases Hw with ⟨rfl, rfl⟩ | ⟨hne, h1, h2⟩
        · exact ⟨by decide, by decide, by simp, by simp⟩
        · rw [(Hd hne).2]; exact ⟨by zomega, h2, rfl, rfl⟩
      obtain ⟨hs1, hs2, hs3, hs4⟩ := hsz
      rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z size ∧
        sint.Z size ≤ t.length from ⟨by decide, by zomega, hs2⟩)]
      generalize hp : List.take (sint.nat size - 0) (List.drop 0 t) = p
      wp_auto
      have hidx : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.len := by zomega
      rw [ite_eq_left hidx]
      wp_apply wp_store_slice_index a (sint.Z i) _ _ $$ [Ha] as Ha
      · iframe; ipureintro
        simp only [List.length_append, List.length_replicate]; zomega
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hl
      have htl : sint.Z (W64 (t.length : Int)) = t.length := by word
      rw [ite_eq_left (by rw [htl]; zomega)]
      wp_auto
      have hi1 : sint.Z (i + W64 1) = fs.length + 1 := by word
      rw [show (sint.Z i).toNat = fs.length by zomega,
        strings.set_append_replicate _ _ _ _ (by zomega)]
      wp_for_post
      iframe
      iexists _, _, (fs ++ [p])
      iframe
      isplitl [Ha]
      · rw [show sint.nat N - fs.length - 1 = sint.nat N - (fs.length + 1) by zomega]
        simp only [List.length_append, List.length_singleton]
        iexact Ha
      ipureintro
      simp only [List.length_append, List.length_singleton]
      refine ⟨⟨by zomega, by zomega⟩, ?_⟩
      rw [Hcut, show sint.nat N - fs.length = (sint.nat N - (fs.length + 1) - 1) + 2 by zomega,
        strings.explodeCut, List.append_assoc, List.singleton_append, ← hp, Nat.sub_zero, List.drop_zero,
        hs3, List.take_of_length_le (l := List.drop _ t) (by simp only [List.length_drop]; zomega), hs4,
        show sint.nat N - (fs.length + 1) - 1 + 1 = sint.nat N - (fs.length + 1) by zomega]
    · rw [decide_eq_false hlt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      wp_if_destruct
      · -- the last piece: the rest of `s`
        have hidx : 0 ≤ sint.Z (N - W64 1) ∧ sint.Z (N - W64 1) < sint.Z a.len := by zomega
        rw [ite_eq_left hidx]
        wp_apply wp_store_slice_index a (sint.Z (N - W64 1)) _ t $$ [Ha] as Ha
        · iframe; ipureintro
          simp only [List.length_append, List.length_replicate]; zomega
        have h1 : sint.nat N - fs.length = 1 := by zomega
        rw [show (sint.Z (N - W64 1)).toNat = fs.length by zomega,
          strings.set_append_replicate _ _ _ _ (by zomega), h1, Nat.sub_self, List.replicate_zero,
          List.append_nil]
        rw [h1, strings.explodeCut] at Hcut
        rw [← hN2, Hcut]
        wp_auto
        iapply HΦ
        iframe
      · -- no piece
        have h1 : sint.nat N = 0 := by zomega
        have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by zomega)
        subst hfs
        rw [h1, List.length_nil, Nat.sub_zero, List.replicate_zero, List.append_nil]
        rw [h1, strings.explodeCut] at hN2
        rw [← hN2]
        try wp_auto
        iapply HΦ
        iframe

end proof

end Perennial
