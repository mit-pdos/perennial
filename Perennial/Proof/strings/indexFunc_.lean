/-
The proof of `strings.indexFunc`.
-/
module

public import Perennial.Spec.strings.indexFunc_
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

theorem strings.indexFunc.wp_proof : strings.indexFunc.spec (GF := GF) (hG := hG) := by
  intro s f truth p R
  wp_start as ⟨#Hf, HR⟩
  wp_auto
  wp_apply (wp_string_for_range_len s _ (fun j => iprop(
      «$res0_ptr» ↦ zero_val w64 ∗ (∃ v : w32, r_ptr ↦ v) ∗ (∃ k : w64, i_ptr ↦ k) ∗
      "f" ∷ f_ptr ↦ f ∗ "truth" ∷ truth_ptr ↦ truth ∗ R ∗
      (⌜strings.indexPred (fun r => p r == truth) s < 2 ^ 63⌝ ∗ R -∗
        Φ #(W64 (strings.indexPred (fun r => p r == truth) s))) ∗
      ⌜∀ e ∈ (go.runes s).take j, (p e.2 == truth) = false⌝))) $$ [«$res0» r i f truth HR HΦ]
  · iframe
    ipureintro; simp
  · imodintro
    iintro %j %k %rv %hk %hlen ⟨Hres, ⟨%v, Hr⟩, ⟨%k0, Hi⟩, f, truth, HR, HΦ, %Hno⟩
    wp_auto
    have htake : (go.runes s).take (j + 1) = (go.runes s).take j ++ [(k, rv)] := by
      rw [List.take_add_one, hk]; rfl
    have hkl : k < s.length := (go.runes_mem s _ (List.mem_of_getElem? hk)).1
    wp_apply Hf $$ %rv HR as HR
    wp_if_destruct
    · iapply forRangePostcondition_return
      wp_auto
      rw [strings.indexPred_eq_of _ s j (k, rv) hk (by simp) (by simpa using Hno)]
      iapply HΦ
      iframe HR
      ipureintro; dsimp only; omega
    · have hp : (p rv == truth) = false := by simpa using Hif
      iapply forRangePostcondition_do
      iframe
      ipureintro
      rw [htake]
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact Hno e he
      · rw [List.mem_singleton.1 he]; exact hp
  · iintro ⟨Hres, Hr, Hi, f, truth, HR, HΦ, %Hno⟩
    wp_auto
    rw [List.take_length] at Hno
    rw [strings.indexPred_eq_neg _ s Hno]
    iapply HΦ
    iframe HR
    ipureintro; omega

end proof

end Perennial
