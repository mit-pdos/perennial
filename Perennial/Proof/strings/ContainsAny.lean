/-
The proof of `strings.ContainsAny`.
-/
module

public import Perennial.Spec.strings.ContainsAny
public import Perennial.Spec.strings.IndexAny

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

theorem strings.ContainsAny.wp_proof
    (wp_IndexAny : strings.IndexAny.spec (GF := GF) (hG := hG)) :
    strings.ContainsAny.spec (GF := GF) (hG := hG) := by
  intro s chars
  wp_start as #Hinit
  wp_auto
  wp_apply wp_IndexAny as %i %Hi
  iapply HΦ
  ipureintro
  intro hascii hb
  rw [Hi hascii] at hb
  unfold strings.indexAnyByte at hb
  split at hb
  · rename_i h
    obtain ⟨c, hc, hp⟩ := List.findIdx_lt_length.mp h
    exact ⟨c, hc, by simpa using hp⟩
  · exfalso; revert hb; word

end proof

end Perennial
