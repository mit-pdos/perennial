/-
The proof of `math/big.scanSign`.
-/
module

public import Perennial.Spec.math.big.scanSign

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

open math.big in
theorem math.big.scanSign.wp_proof :
    math.big.scanSign.spec (GF := GF) (hG := hG) := fun r S bs eof i => by
  wp_start as ⟨#Hr,HS⟩
  wp_auto
  wp_apply wp_readByte r S bs eof i $$ [$Hr $HS] as %b %err (⟨%hb,HS⟩ | ⟨%he,HS⟩)
  · rw [hb.1,hb.2]
    wp_auto
    wp_if_destruct
    · simp; iapply HΦ; iframe; ipureintro; exact ⟨rfl,rfl⟩
    wp_if_destruct
    · simp; iapply HΦ; iframe; ipureintro; exact ⟨rfl,rfl⟩
    wp_apply wp_unreadByte r S bs eof i $$ [$Hr $HS] as HS
    simp_all
    iapply HΦ; iframe; ipureintro; exact ⟨rfl,rfl⟩
  rw [he.2,List.getElem?_eq_none (by omega : bs.length ≤ i)]
  wp_auto
  simp; iapply HΦ; iframe; ipureintro; exact ⟨rfl,rfl⟩

end proof

end Perennial
