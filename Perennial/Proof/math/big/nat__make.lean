/-
The proof of `math/big.nat.make`.
-/
module

public import Perennial.Spec.math.big.nat__make

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.nat.make.wp_proof :
    math.big.nat.make.spec (GF := GF) (hG := hG) := fun s n hn hb => by
  wp_start as -
  wp_auto
  wp_if_destruct
  · rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z n ∧ sint.Z n ≤ sint.Z s.cap by word)]
    wp_auto
    iapply HΦ
    rw [ite_eq_left Hif]
    ipureintro; rfl
  have h := Hif
  wp_if_destruct
  · wp_apply wp_slice_make2 (V := w64) (W64 1) as %r ⟨Hr, Hrc⟩
    · ipureintro; decide
    ihave %hr := ownSlice_len $$ Hr
    iapply HΦ
    rw [ite_eq_right h]
    iexists _
    iframe
    ipureintro
    simp only [List.length_replicate] at hr
    word
  wp_apply wp_slice_make3 (V := w64) n (n + W64 4) ⟨hn, by word⟩ as %r ⟨Hr, Hrc, -⟩
  ihave %hr := ownSlice_len $$ Hr
  iapply HΦ
  rw [ite_eq_right h]
  iexists _
  iframe
  ipureintro
  simp only [List.length_replicate] at hr
  word

end proof

end Perennial
