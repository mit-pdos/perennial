/-
The proof of `strings.Builder.WriteRune`.
-/
module

public import Perennial.Spec.strings.Builder__WriteRune
public import Perennial.Spec.strings.Builder__copyCheck
public import Perennial.Spec.unicode.utf8.AppendRune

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

theorem strings.Builder.WriteRune.wp_proof
    (wp_copyCheck : strings.Builder.copyCheck.spec (GF := GF) (hG := hG))
    (wp_AppendRune : unicode.utf8.AppendRune.spec (GF := GF) (hG := hG)) :
    strings.Builder.WriteRune.spec (GF := GF) (hG := hG) := by
  intro l s r
  wp_start as Hown
  unfold strings.ownBuilder
  icases Hown with ⟨%used, %buf, %dq, %Hnn, Haddr, Hbf, Hbuf, Hcap, %Hdq⟩
  wp_auto
  wp_apply wp_copyCheck $$ [Haddr] as Haddr
  · iframe Haddr; ipureintro; exact Hnn
  ihave %Hlen := ownSlice_len _ _ _ $$ Hbuf
  wp_apply wp_AppendRune buf s dq r $$ [Hbuf Hcap] as %buf' ⟨Hbuf, Hcap, -⟩
  · iframe Hbuf Hcap; ipureintro; exact Hdq
  ihave %Hlen' := ownSlice_len _ _ _ $$ Hbuf
  rw [List.length_append] at Hlen'
  rw [show buf'.len - buf.len = W64 (go.runeString (sint.Z r)).length by word]
  iapply HΦ
  iexists true, buf', dq
  iframe Haddr Hbf Hbuf Hcap
  ipureintro; exact ⟨Hnn, Hdq⟩

end proof

end Perennial
