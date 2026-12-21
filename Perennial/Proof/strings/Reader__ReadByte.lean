/-
The proof of `strings.Reader.ReadByte`.
-/
module

public import Perennial.Spec.strings.Reader__ReadByte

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

theorem strings.Reader.ReadByte.wp_proof :
    strings.Reader.ReadByte.spec (GF := GF) (hG := hG) := by
  intro r s i prev eof hi
  wp_start as ⟨#Heof,Hr⟩
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %len
  wp_if_destruct
  · iapply HΦ
    rw [ite_eq_right (by word)]
    iframe; ipureintro; exact ⟨rfl,rfl⟩
  have lt : i.toNat < s.length := by word
  rw [ite_eq_left hi,show sint.nat i = i.toNat by word,List.getElem?_eq_getElem lt]
  wp_auto
  iapply HΦ; rw [ite_eq_left lt]
  iframe; ipureintro; exact ⟨rfl,rfl⟩

end proof

end Perennial
