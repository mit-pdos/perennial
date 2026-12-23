/-
The proof of `internal.strconv.dboxDigits`.
-/
module

public import Perennial.Spec.internal.strconv.dboxDigits
public import Perennial.Spec.internal.strconv.formatBase10

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

theorem internal.strconv.dboxDigits.wp_proof
    (wp_formatBase10 : internal.strconv.formatBase10.spec (GF := GF) (hG := hG)) :
    internal.strconv.dboxDigits.spec (GF := GF) (hG := hG) := by
  intro d dv xs m e hx
  wp_start as ⟨Hd, Hs⟩
  wp_auto
  ihave %Hl := ownSlice_len _ _ _ $$ Hs
  ihave %Hw := ownSlice_wf _ _ _ $$ Hs
  wp_apply wp_formatBase10 _ _ m hx $$ Hs as %j ⟨%Hj, Hs⟩
  have hl := internal.strconv.fmtUint10_length_le m
  have hjn : (sint.nat j : Int) = sint.Z j := by word
  have htake : (List.take (sint.nat j) xs).length = sint.nat j := by simp; omega
  rw [ite_eq_left ⟨by word, by word, by word⟩]
  wp_auto
  ihave Hs := (ownSlice_trivial_slice (V := w8) _ _ _).1 $$ Hs
  ihave ⟨Hpre, Hsuf⟩ :=
    (ownSlice_split (V := w8) j _ _ _ (W64 0) _ ⟨by word, by word, by word⟩).1 $$ Hs
  rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, List.drop_left' htake]
  iapply HΦ
  iexists _
  iframe Hd
  unfold internal.strconv.ownDigits
  iexists _
  iframe Hsuf
  ipureintro
  simp only
  word

end proof

end Perennial
