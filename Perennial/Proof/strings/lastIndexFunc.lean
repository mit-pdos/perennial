/-
The proof of `strings.lastIndexFunc`.
-/
module

public import Perennial.Spec.strings.lastIndexFunc
public import Perennial.Spec.unicode.utf8.DecodeLastRuneInString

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

theorem strings.lastIndexFunc.wp_proof
    (wp_DecodeLastRuneInString : unicode.utf8.DecodeLastRuneInString.spec (GF := GF) (hG := hG)) :
    strings.lastIndexFunc.spec (GF := GF) (hG := hG) := by
  intro s f truth p R
  wp_start as ⟨#Hf, HR⟩
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  have hZ : sint.Z (W64 (s.length : Int)) = s.length := by word
  generalize hq : (fun r => p r == truth) = q
  ihave IH : iprop(∃ (k : w64), "i" ∷ i_ptr ↦ k ∗ "HR" ∷ R ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ s.length ∧
        strings.lastIndexPred q s = strings.lastIndexPred q (s.take (sint.nat k))⌝) $$ [i HR]
  · iexists _
    iframe
    ipureintro
    refine ⟨by omega, by omega, ?_⟩
    rw [List.take_of_length_le (by word)]
  wp_for IH
  obtain ⟨Hk0, Hkl, Hkp⟩ := Hk
  wp_if_destruct
  · rw [ite_eq_left ⟨by decide, by word, by word⟩]
    wp_auto
    wp_apply wp_DecodeLastRuneInString as %r %size %Hsz
    have hlen : (s.take (sint.nat k)).length = sint.nat k := by rw [List.length_take]; word
    simp only [List.drop_zero, Nat.sub_zero, hlen] at Hsz ⊢
    have Hsz := Hsz.2 (fun h => by rw [h] at hlen; simp at hlen; word)
    obtain ⟨h1, h2, hr⟩ := Hsz
    have hk' : sint.nat (k - size) = sint.nat k - sint.nat size := by word
    have hkn : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg Hk0
    have hkZ : sint.Z (k - size) = sint.Z k - sint.Z size := by word
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)] at hr
    have hstep := strings.lastIndexPred_last q (s.take (sint.nat k)) (sint.nat k - sint.nat size) r
      (by rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)]; exact hr)
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)] at hstep
    wp_apply Hf $$ HR as HR
    wp_if_destruct
    · have hqr : q r = true := by subst hq; simp
      rw [hqr, ite_eq_left rfl] at hstep
      wp_for_post
      rw [Hkp, hstep, show W64 ((sint.nat k - sint.nat size : Nat) : Int) = k - size by word]
      iapply HΦ
      iframe HR
      ipureintro
      word
    · have hqr : q r = false := by subst hq; simpa using Hif
      rw [hqr, ite_eq_right (by simp)] at hstep
      wp_for_post
      iframe
      iexists _
      iframe
      ipureintro
      rw [hk', hkZ]
      exact ⟨by omega, by omega, Hkp.trans hstep⟩
  · try wp_auto
    have : sint.nat k = 0 := by word
    rw [Hkp, this, List.take_zero, show strings.lastIndexPred q [] = -1 from rfl]
    iapply HΦ
    iframe HR
    ipureintro; decide

end proof

end Perennial
