/-
The proof of `strings.TrimRightFunc`.
-/
module

public import Perennial.Spec.strings.TrimRightFunc
public import Perennial.Spec.strings.lastIndexFunc
public import Perennial.Spec.unicode.utf8.DecodeRuneInString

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

theorem strings.TrimRightFunc.wp_proof
    (wp_lastIndexFunc : strings.lastIndexFunc.spec (GF := GF) (hG := hG))
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG)) :
    strings.TrimRightFunc.spec (GF := GF) (hG := hG) := by
  intro s f p R
  wp_start as ⟨#Hf, HR⟩
  wp_auto
  wp_apply wp_lastIndexFunc s f false p R $$ [$Hf $HR] as ⟨%Hlt, HR⟩
  rw [strings.trimRightPred_eq]
  have hb := strings.lastIndexPred_bounds (fun r => p r == false) s
  generalize strings.lastIndexPred (fun r => p r == false) s = k at Hlt hb ⊢
  have hk0 : sint.Z (W64 k) = k := by word
  wp_if_destruct
  · have hk : 0 ≤ k := by word
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
    rw [ite_eq_left hk, ite_eq_left ⟨by omega, by word, by word⟩]
    wp_auto
    wp_apply wp_DecodeRuneInString as %r %size %Hsz
    rw [show sint.nat (W64 k) = k.toNat by word, List.take_of_length_le (by
      rw [List.length_drop]; have := Hlt; have := hb.2; word)] at Hsz
    have hne : s.drop k.toNat ≠ [] := fun h => by
      have := congrArg List.length h; rw [List.length_drop] at this; simp at this; omega
    have hsz := (Hsz.2.2 hne).2
    have hd := go.decodeRune_drop s k.toNat
    have hs := go.decodeRune_snd s k.toNat (by omega)
    have he : (go.decodeRune s k.toNat).2 = k.toNat + sint.nat size := by rw [hd, hsz]
    have hs0 : 0 ≤ sint.Z size := by
      have := Hsz.1
      unfold unicode.utf8.decodeWidthOk at this
      rcases this with h | h
      · exact absurd h.1 hne
      · omega
    have hki : sint.nat (W64 k + size) = (go.decodeRune s k.toNat).2 := by word
    have hkZ : sint.Z (W64 k + size) = ((go.decodeRune s k.toNat).2 : Int) := by word
    rw [ite_eq_left ⟨by decide, by omega, by omega⟩]
    wp_auto
    rw [hki, List.drop_zero, Nat.sub_zero]
    iapply HΦ
    iframe HR
  · have hk : k = -1 := by word
    subst hk
    rw [ite_eq_right (by decide), ite_eq_left ⟨by decide, by decide, by simp⟩]
    wp_auto
    rw [show sint.nat (W64 (-1) + W64 1) = 0 from by decide, List.take_zero]
    iapply HΦ
    iframe HR

end proof

end Perennial
