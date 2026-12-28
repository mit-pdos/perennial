/-
The proof of `strings.genSplit`.
-/
module

public import Perennial.Spec.strings.genSplit
public import Perennial.Spec.strings.explode
public import Perennial.Spec.strings.Count
public import Perennial.Spec.strings.Index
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

theorem strings.genSplit.wp_proof
    (wp_explode : strings.explode.spec (GF := GF) (hG := hG))
    (wp_Count : strings.Count.spec (GF := GF) (hG := hG))
    (wp_Index : strings.Index.spec (GF := GF) (hG := hG)) :
    strings.genSplit.spec (GF := GF) (hG := hG) := by
  intro s sep ss n Hss0 Hss
  wp_start as #Hinit
  wp_auto
  wp_if_destruct
  · rw [show strings.splitPieces s sep (sint.nat ss) (sint.Z (W64 0)) = [] by
      unfold strings.splitPieces; rw [ite_eq_left (by rfl)]]
    iapply HΦ
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro; exact fun _ => rfl
  have hn0 : n ≠ W64 0 := Hif
  have hnz : sint.Z n ≠ 0 := fun h => hn0 (by word)
  wp_if_destruct
  · wp_apply wp_explode s n as %sl ⟨Hsl, Hcap⟩
    rw [show strings.splitPieces s [] (sint.nat ss) (sint.Z n) = strings.explodePieces s (sint.Z n) by
      unfold strings.splitPieces; rw [ite_eq_right hnz, ite_eq_left rfl]]
    iapply HΦ
    iframe
    ipureintro; exact fun h => absurd h hn0
  have hsep : sep ≠ [] := Hif
  have hocc := strings.countOcc_le sep hsep _ s (Nat.le_refl _)
  have hcount : strings.count s sep = strings.countOcc s sep := by
    unfold strings.count; rw [ite_eq_right hsep]
  have hpos : ∀ k, (if 0 < sint.Z n then (sint.Z n - 1).toNat else s.length) = k →
      strings.cutAux sep (sint.nat ss) k s = strings.splitPieces s sep (sint.nat ss) (sint.Z n) := by
    intro k hk; subst hk
    unfold strings.splitPieces; rw [ite_eq_right hnz, ite_eq_right hsep]
  have hall : ∀ k k', strings.countOcc s sep ≤ k → strings.countOcc s sep ≤ k' →
      strings.cutAux sep (sint.nat ss) k s = strings.cutAux sep (sint.nat ss) k' s := by
    intro k k' h h'
    rw [strings.cutAux_all sep hsep _ k s h, strings.cutAux_all sep hsep _ k' s h']
  have h0 : sint.Z (W64 0) = 0 := rfl
  -- the three ways to the number `N` of pieces allocated: `Count(s, sep)+1`, `len(s)+1` or `n`
  wp_if_destruct
  focus
    have hneg : sint.Z n < 0 := Hif
    wp_apply wp_Count
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hlen
    have hlen : s.length < 2 ^ 63 - 1 := by unfold maxAddr at hlen; omega
    have hl1 : sint.Z (W64 (s.length : Int) + W64 1) = s.length + 1 := by word
    rw [hcount]
    have hN : 1 ≤ sint.Z (W64 (strings.countOcc s sep : Int) + W64 1) ∧
        sint.Z (W64 (strings.countOcc s sep : Int) + W64 1) ≤ s.length + 1 ∧
        strings.cutAux sep (sint.nat ss)
          (sint.nat (W64 (strings.countOcc s sep : Int) + W64 1) - 1) s =
          strings.splitPieces s sep (sint.nat ss) (sint.Z n) := by
      have h1 : sint.Z (W64 (strings.countOcc s sep : Int) + W64 1) =
        strings.countOcc s sep + 1 := by word
      refine ⟨by zomega, by zomega, ?_⟩
      rw [← hpos s.length (by rw [ite_eq_right (by zomega)])]
      exact hall _ _ (by zomega) hocc
    rw [decide_eq_false (by zomega)]
    generalize W64 (strings.countOcc s sep : Int) + W64 1 = N at hN ⊢
    wp_auto
  rotate_left
  focus
    have hnn : 0 < sint.Z n := by
      have : ¬ sint.Z n < 0 := Hif
      zomega
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hlen
    have hlen : s.length < 2 ^ 63 - 1 := by unfold maxAddr at hlen; omega
    have hl1 : sint.Z (W64 (s.length : Int) + W64 1) = s.length + 1 := by word
    wp_if_destruct
    focus
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      have hN : 1 ≤ sint.Z (W64 (s.length : Int) + W64 1) ∧
          sint.Z (W64 (s.length : Int) + W64 1) ≤ s.length + 1 ∧
          strings.cutAux sep (sint.nat ss) (sint.nat (W64 (s.length : Int) + W64 1) - 1) s =
            strings.splitPieces s sep (sint.nat ss) (sint.Z n) := by
        refine ⟨by zomega, by zomega, ?_⟩
        rw [← hpos _ rfl, ite_eq_left hnn]
        exact hall _ _ (by zomega) (by zomega)
      generalize W64 (s.length : Int) + W64 1 = N at hN ⊢
    rotate_left
    focus
      have hN : 1 ≤ sint.Z n ∧ sint.Z n ≤ s.length + 1 ∧
          strings.cutAux sep (sint.nat ss) (sint.nat n - 1) s =
            strings.splitPieces s sep (sint.nat ss) (sint.Z n) := by
        refine ⟨by zomega, by zomega, ?_⟩
        rw [← hpos _ rfl, ite_eq_left hnn]
        congr 1; zomega
      generalize hNn : n = N at hN
      rw [hNn] at hn0
  all_goals
    obtain ⟨hN1, hN2, hN3⟩ := hN
    wp_apply wp_slice_make2 (V := GoString) $$ [] as %a ⟨Ha, Hacap⟩
    · ipureintro; zomega
    ihave %Hal := ownSlice_len _ _ _ $$ Ha
    rw [List.length_replicate] at Hal
    have hNm : sint.Z (N - W64 1) = sint.Z N - 1 := by word
    ihave IH : iprop(∃ (i : w64) (t : GoString) (fs : List GoString),
        "i" ∷ i_ptr ↦ i ∗ "s" ∷ s_ptr ↦ t ∗
        "Ha" ∷ a ↦* (fs ++ List.replicate (sint.nat N - fs.length) (zero_val GoString)) ∗
        "%Hi" ∷ ⌜sint.Z i = fs.length ∧ fs.length < sint.nat N⌝ ∗
        "%Hcut" ∷ ⌜strings.cutAux sep (sint.nat ss) (sint.nat N - 1) s =
          fs ++ strings.cutAux sep (sint.nat ss) (sint.nat N - 1 - fs.length) t⌝) $$ [i s Ha]
    · iexists _, s, []
      simp only [List.nil_append, List.length_nil, Nat.sub_zero]
      iframe
      ipureintro; refine ⟨⟨by trivial, by zomega⟩, by trivial⟩
    wp_for IH
    obtain ⟨Hi1, Hi2⟩ := Hi
    by_cases hlt : sint.Z i < sint.Z (N - W64 1)
    focus
      rw [decide_eq_true hlt, ite_eq_left (by simp)]
      wp_auto
      wp_apply wp_Index as %Hl
      have Hl := Hl hsep
      have hb := internal.bytealg.index_bounds t sep
      have hk : sint.nat N - 1 - fs.length = (sint.nat N - 1 - (fs.length + 1)) + 1 := by zomega
      wp_if_destruct
      rotate_left
      · -- an instance of `sep`: one more piece
        have hf : 0 ≤ internal.bytealg.index t sep := by
          refine Classical.byContradiction fun h => Hif ?_
          have : internal.bytealg.index t sep = -1 := by zomega
          rw [this]; decide
        have hle := hb.2 hf
        have hhi : sint.Z (W64 (internal.bytealg.index t sep) + ss) =
            internal.bytealg.index t sep + sint.Z ss := by word
        rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧
          sint.Z (W64 0) ≤ sint.Z (W64 (internal.bytealg.index t sep) + ss) ∧
          sint.Z (W64 (internal.bytealg.index t sep) + ss) ≤ t.length from
            ⟨by decide, by rw [hhi, show sint.Z (W64 0) = 0 from rfl]; zomega, by zomega⟩)]
        generalize hp : List.take (sint.nat (W64 (internal.bytealg.index t sep) + ss) - 0)
          (List.drop 0 t) = p
        wp_auto
        have hidx : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.len := by zomega
        rw [ite_eq_left hidx]
        wp_apply wp_store_slice_index a (sint.Z i) _ _ $$ [Ha] as Ha
        · iframe; ipureintro
          simp only [List.length_append, List.length_replicate]; zomega
        wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        have hlo : sint.Z (W64 (internal.bytealg.index t sep) + W64 (sep.length : Int)) =
            internal.bytealg.index t sep + sep.length := by word
        have htl : sint.Z (W64 (t.length : Int)) = t.length := by word
        rw [ite_eq_left (by rw [hlo, htl]; zomega)]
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
        rw [Hcut, hk, strings.cutAux, ite_eq_left hf, List.append_assoc, List.singleton_append,
          ← hp, Nat.sub_zero, List.drop_zero,
          show sint.nat (W64 (internal.bytealg.index t sep) + ss) =
            (internal.bytealg.index t sep).toNat + sint.nat ss by zomega,
          show sint.nat (W64 (internal.bytealg.index t sep) + W64 (sep.length : Int)) =
            (internal.bytealg.index t sep).toNat + sep.length by zomega,
          List.take_of_length_le (l := List.drop _ t) (by simp only [List.length_drop]; zomega)]
      have hnf : ¬ 0 ≤ internal.bytealg.index t sep := by
        intro h; have := hb.2 h; revert Hif; word
      have hlast : strings.cutAux sep (sint.nat ss) (sint.nat N - 1 - fs.length) t = [t] := by
        rw [hk, strings.cutAux, ite_eq_right hnf]
      wp_for_post
    rotate_left
    focus
      rw [decide_eq_false hlt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_auto
      have hlast : strings.cutAux sep (sint.nat ss) (sint.nat N - 1 - fs.length) t = [t] := by
        rw [show sint.nat N - 1 - fs.length = 0 by zomega, strings.cutAux]
    -- the last piece: the rest of `s`, stored after the loop
    all_goals
      try wp_auto
      have hidx : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z a.len := by zomega
      rw [ite_eq_left hidx]
      wp_apply wp_store_slice_index a (sint.Z i) _ t $$ [Ha] as Ha
      · iframe; ipureintro
        simp only [List.length_append, List.length_replicate]; zomega
      rw [show (sint.Z i).toNat = fs.length by zomega, strings.set_append_replicate _ _ _ _ (by zomega)]
      wp_auto
      ihave %Hwf := ownSlice_wf $$ Ha
      have hi1 : sint.Z (i + W64 1) = fs.length + 1 := by word
      rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z (i + W64 1) ∧
        sint.Z (i + W64 1) ≤ sint.Z a.cap from ⟨by decide, by rw [hi1]; exact Int.natCast_nonneg _, by zomega⟩)]
      wp_auto
      icases ownSlice_slice_with_cap (W64 0) (i + W64 1) a _
        ⟨by decide, by rw [hi1]; exact Int.natCast_nonneg _, by zomega⟩ $$ [$Ha $Hacap] with ⟨-, Hr, Hrc⟩
      rw [show subslice (sint.nat (W64 0)) (sint.nat (i + W64 1))
          ((fs ++ [t]) ++ List.replicate (sint.nat N - fs.length - 1) (zero_val GoString)) = fs ++ [t] by
        rw [show sint.nat (W64 0) = 0 from rfl, show sint.nat (i + W64 1) = fs.length + 1 by zomega]
        unfold subslice
        rw [List.drop_zero, List.take_append_of_le_length (by simp)]
        exact List.take_of_length_le (by simp)]
      rw [← hN3, Hcut, hlast]
      iapply HΦ
      iframe
      ipureintro; exact fun h => absurd h hn0

end proof

end Perennial
