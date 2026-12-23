/-
The proof of `strings.TrimLeftFunc`.
-/
module

public import Perennial.Spec.strings.TrimLeftFunc
public import Perennial.Spec.strings.indexFunc_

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

theorem strings.TrimLeftFunc.wp_proof
    (wp_indexFunc : strings.indexFunc.spec (GF := GF) (hG := hG)) :
    strings.TrimLeftFunc.spec (GF := GF) (hG := hG) := by
  intro s f p R
  wp_start as ⟨#Hf, HR⟩
  wp_auto
  wp_apply wp_indexFunc s f false p R $$ [$Hf $HR] as ⟨%Hlt, HR⟩
  rw [strings.trimLeftPred_eq]
  have hb := strings.indexPred_bounds (fun r => p r == false) s
  generalize strings.indexPred (fun r => p r == false) s = k at Hlt hb ⊢
  wp_if_destruct
  · try wp_auto
    have hk : k = -1 := by
      have : sint.Z (W64 k) = sint.Z (W64 (-1)) := by rw [Hif]
      word
    rw [ite_eq_left hk]
    iapply HΦ
    iframe HR
  · have hk : k ≠ -1 := fun h => Hif (by rw [h])
    have hk0 : sint.Z (W64 k) = k := by word
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
    rw [ite_eq_right hk, ite_eq_left ⟨by omega, by word, by word⟩]
    wp_auto
    rw [show sint.nat (W64 k) = k.toNat by word, List.take_of_length_le (by
      rw [List.length_drop]; have := Hlt; have := hb.2; word)]
    iapply HΦ
    iframe HR

end proof

end Perennial
