/-
The proof of `bytes.Reader.ReadByte`.
-/
module

public import Perennial.Spec.bytes.Reader__ReadByte

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

theorem bytes.Reader.ReadByte.wp_proof :
    bytes.Reader.ReadByte.spec (GF := GF) (hG := hG) := by
  intro r s bs dq i prev eof hi
  wp_start as ⟨#Heof,Hs,Hr⟩
  ihave %len := ownSlice_len $$ Hs
  wp_auto
  wp_if_destruct
  · iapply HΦ
    rw [ite_eq_right (by word)]
    iframe; ipureintro; exact ⟨rfl,rfl⟩
  have lt : i.toNat < bs.length := by word
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index s (sint.Z i) bs dq bs[i.toNat] hi $$ [Hs] as Hs
  · iframe; ipureintro; rw [show (sint.Z i).toNat = i.toNat by word]; exact List.getElem?_eq_getElem lt
  iapply HΦ; rw [ite_eq_left lt]
  iframe; ipureintro; exact ⟨List.getElem?_eq_getElem lt,rfl⟩

end proof

end Perennial
