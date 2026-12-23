/-
The proof of `strings.TrimSpace`.
-/
module

public import Perennial.Spec.strings.TrimSpace
public import Perennial.Spec.strings.TrimFunc
public import Perennial.Spec.strings.TrimRightFunc
public import Perennial.Spec.unicode.IsSpace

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

theorem strings.TrimSpace.wp_proof
    (wp_TrimFunc : strings.TrimFunc.spec (GF := GF) (hG := hG))
    (wp_TrimRightFunc : strings.TrimRightFunc.spec (GF := GF) (hG := hG))
    (wp_IsSpace : unicode.IsSpace.spec (GF := GF) (hG := hG)) :
    strings.TrimSpace.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hpkg
  ihave #Hasc := strings.isInit_access $$ Hpkg
  iunfold strings.isInit at Hasc
  wp_auto
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  have hln : ((sint.nat sl.len : Nat) : Int) = sint.Z sl.len := Int.toNat_of_nonneg Hlen.2
  have Hl0 := Hlen.1
  ihave %Hcap := ownSlice_wf $$ Hsl
  ihave IH : iprop(∃ (k lv : w64) (cv : w8), "i" ∷ i_ptr ↦ k ∗ "lo" ∷ lo_ptr ↦ lv ∗ "c" ∷ c_ptr ↦ cv ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ s.length ∧
        strings.trimSpace s = strings.trimSpace (s.drop (sint.nat k))⌝) $$ [i lo c]
  · iexists _, _, _
    iframe
    ipureintro
    exact ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega, rfl⟩
  wp_for IH
  obtain ⟨Hk0, HkL, Hks⟩ := Hk
  have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg Hk0
  wp_if_destruct
  · have hklt : sint.nat k < s.length := by omega
    obtain ⟨b, hbe, hdrop⟩ : ∃ b, s[sint.nat k]? = some b ∧
        s.drop (sint.nat k) = b :: s.drop (sint.nat k + 1) :=
      ⟨_, List.getElem?_eq_getElem hklt, List.drop_eq_getElem_cons hklt⟩
    rw [ite_eq_left (by omega)]
    wp_apply wp_load_slice_index sl (sint.Z k) s _ b Hk0 $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hbe
    have hi128 : uint.Z (W8 128) = 128 := rfl
    have hsl : sint.Z (W64 (s.length : Int)) = s.length := by word
    have hall : (s.drop (sint.nat k)).take (sint.nat (W64 (s.length : Int)) - sint.nat k) =
        s.drop (sint.nat k) := List.take_of_length_le (by rw [List.length_drop]; word)
    wp_if_destruct
    · -- not ASCII: `TrimFunc(s[lo:], unicode.IsSpace)`
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      rw [ite_eq_left ⟨by omega, by omega, by omega⟩, hall]
      wp_auto
      wp_apply wp_TrimFunc _ (functions unicode.IsSpace []) unicode.isSpace iprop(True) $$ []
      · isplitl []
        rotate_left
        · itrivial
        imodintro
        iintro %r
        imodintro
        iintro %Ψ - HΨ
        wp_apply wp_IsSpace
        iapply HΨ
        itrivial
      wp_for_post
      rw [Hks]
      unfold strings.trimSpace
      iapply HΦ
      itrivial
    have hbA : uint.Z b < 0x80 := by omega
    have hbN : b.toNat < 128 := by simp only [uint.Z] at hbA; omega
    wp_apply strings.wp_load_asciiSpace b
    · iexact Hasc
    cases hsp : strings.isAsciiSpace b
    case true =>
      -- white space: go on
      rw [show decide ((if true = true then W8 1 else W8 0) = W8 0) = false from rfl]
      wp_auto
      wp_for_post
      iframe
      iexists (k + W64 1), _, _
      iframe
      ipureintro
      have h1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
      refine ⟨by omega, by omega, ?_⟩
      rw [Hks, hdrop, show sint.nat (k + W64 1) = sint.nat k + 1 by word]
      unfold strings.trimSpace strings.trimPred
      rw [strings.trimLeftPred_cons_ascii _ _ _ hbN, strings.isSpace_ascii b hbA, hsp]
      rfl
    -- the first byte `b` that is not white space: from here only the end is trimmed
    rw [show decide ((if false = true then W8 1 else W8 0) = W8 0) = true from rfl]
    wp_auto
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    rw [ite_eq_left ⟨by omega, by omega, by omega⟩, hall]
    wp_auto
    have hR : strings.trimSpace s = strings.trimRightPred unicode.isSpace (s.drop (sint.nat k)) := by
      rw [Hks, hdrop]
      unfold strings.trimSpace strings.trimPred
      rw [strings.trimLeftPred_cons_ascii _ _ _ hbN, strings.isSpace_ascii b hbA, hsp]
      rfl
    rw [hR]
    have hu0 : (s.drop (sint.nat k))[0]? = some b := by rw [hdrop]; rfl
    have hul : 0 < (s.drop (sint.nat k)).length := by rw [hdrop]; simp
    generalize s.drop (sint.nat k) = u at hu0 hul ⊢
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hul
    ihave IH : iprop(∃ (h : w64), "hi" ∷ hi_ptr ↦ h ∗
        "%Hh" ∷ ⌜0 ≤ sint.Z h ∧ sint.Z h < u.length ∧
          strings.trimRightPred unicode.isSpace u =
            strings.trimRightPred unicode.isSpace (u.take (sint.nat h + 1))⌝) $$ [hi]
    · iexists _
      iframe
      ipureintro
      have h1 : sint.Z (W64 (u.length : Int) - W64 1) = (u.length : Int) - 1 := by word
      refine ⟨by omega, by omega, ?_⟩
      rw [List.take_of_length_le (by word)]
    wp_for IH
    obtain ⟨Hh0, HhL, Hhu⟩ := Hh
    have hhn : ((sint.nat h : Nat) : Int) = sint.Z h := Int.toNat_of_nonneg Hh0
    have hhl : sint.nat h < u.length := by omega
    have h0 : sint.Z (W64 0) = 0 := rfl
    have h0n : sint.nat (W64 0) = 0 := rfl
    have hh1 : sint.Z (h + W64 1) = sint.Z h + 1 := by word
    have hh1n : sint.nat (h + W64 1) = sint.nat h + 1 := by word
    wp_if_destruct
    · obtain ⟨c, hce, htake⟩ : ∃ c, u[sint.nat h]? = some c ∧
          u.take (sint.nat h + 1) = u.take (sint.nat h) ++ [c] :=
        ⟨_, List.getElem?_eq_getElem hhl, List.take_succ_eq_append_getElem hhl⟩
      rw [ite_eq_left (by omega), hce]
      wp_auto
      wp_if_destruct
      · -- not ASCII: `TrimRightFunc(s[:hi+1], unicode.IsSpace)`
        rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
        wp_auto
        rw [hh1n, List.drop_zero, Nat.sub_zero]
        wp_apply wp_TrimRightFunc _ (functions unicode.IsSpace []) unicode.isSpace iprop(True) $$ []
        · isplitl []
          rotate_left
          · itrivial
          imodintro
          iintro %r
          imodintro
          iintro %Ψ - HΨ
          wp_apply wp_IsSpace
          iapply HΨ
          itrivial
        wp_for_post
        wp_for_post
        rw [Hhu]
        iapply HΦ
        itrivial
      have hcA : uint.Z c < 0x80 := by omega
      have hcN : c.toNat < 128 := by simp only [uint.Z] at hcA; omega
      wp_apply strings.wp_load_asciiSpace c
      · iexact Hasc
      cases hsc : strings.isAsciiSpace c
      case true =>
        rw [show decide ((if true = true then W8 1 else W8 0) = W8 0) = false from rfl]
        wp_auto
        -- not the first byte, which is not white space
        have hne : sint.nat h ≠ 0 := fun h' => by
          have : some c = some b := by rw [← hu0, ← hce, h']
          cases this
          rw [hsp] at hsc; cases hsc
        have hm1 : sint.Z (h - W64 1) = sint.Z h - 1 := by word
        wp_for_post
        iframe
        iexists _
        iframe
        ipureintro
        refine ⟨by omega, by omega, ?_⟩
        rw [Hhu, htake, strings.trimRightPred_concat_ascii _ _ _ hcN, strings.isSpace_ascii c hcA, hsc,
          show sint.nat (h - W64 1) + 1 = sint.nat h by word]
        rfl
      rw [show decide ((if false = true then W8 1 else W8 0) = W8 0) = true from rfl]
      wp_auto
      rw [ite_eq_left ⟨by omega, by omega, by omega⟩]
      wp_auto
      rw [hh1n, List.drop_zero, Nat.sub_zero]
      wp_for_post
      wp_for_post
      rw [Hhu, htake, strings.trimRightPred_concat_ascii _ _ _ hcN, strings.isSpace_ascii c hcA, hsc,
        ite_eq_right (by decide)]
      iapply HΦ
      itrivial
    · exfalso; omega
  · have : sint.nat k = s.length := by omega
    rw [this, List.drop_length] at Hks
    rw [Hks, show strings.trimSpace [] = [] from rfl]
    iapply HΦ
    itrivial

end proof

end Perennial
