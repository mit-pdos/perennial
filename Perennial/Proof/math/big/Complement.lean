/-
The temporary magnitudes used by the signed bitwise methods.
-/
module

public import Perennial.Proof.math.big.Binary
public import Perennial.Proof.math.big.Resize
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.nat__add

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Take one off the magnitude of a negative operand, preserving the source. -/
theorem wp_predecessor (wp_sub : nat.sub.spec (GF := GF) (hG := hG))
    (s x one : GoSlice) (ws xs : List w64) (d : Option DFrac)
    (ha : sameInput d s x ws xs) (nx : natNormalized xs) (hp : 0 < natValue xs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ one ↦*□ [W64 1] ∗
        s ↦* ws ∗ operand d x xs }}
      (App (App (Val (slice.nil @!! nat.ty @!! go!"sub")) (Val #x)) (Val #one))
    {{ (u : GoSlice), RET #u; ∃ us : List w64, s ↦* ws ∗ operand d x xs ∗
        operand (some (DFrac.own 1)) u us ∗
        ⌜natNormalized us ∧ natValue us = natValue xs - 1⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Ho, Hs, Hx⟩ HΦ
  icases (half_words _ _).1 $$ Hs with ⟨Hl, Hr⟩
  icases read_operand _ _ _ _ _ ha $$ [$Hl $Hx] with ⟨Hx, Hback⟩
  have h := wp_sub slice.nil x one [] xs [W64 1] (some (d.getD (DFrac.own (1 : Qp).half)))
    (some DFrac.discard) (by simp [sameInput]) (by simp [sameInput]) nx
    (by unfold natNormalized; decide) (by change 1 ≤ natValue xs; omega)
  simp only [operand] at h
  wp_apply h $$ [Hx] as %u ⟨%us, Hu, -, -, Hx, -, %hn⟩
  · iframe Hx Ho
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  icases Hback $$ Hx with ⟨Hl, Hx⟩
  ihave Hs := (half_words _ _).2 $$ [$Hl $Hr]
  iapply HΦ
  iexists us
  iframe Hs Hx
  simp only [operand]
  iframe Hu
  ipureintro
  exact hn

/-- Increment the intermediate result, using the outer call's original
receiver, even when the inner call resized it. -/
theorem wp_successor (wp_add : nat.add.spec (GF := GF) (hG := hG))
    (s x one : GoSlice) (ws xs : List w64) (nx : natNormalized xs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ one ↦*□ [W64 1] ∗
        oldStorage s x ws ∗ x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) }}
      (App (App (Val (s @!! nat.ty @!! go!"add")) (Val #x)) (Val #one))
    {{ (u : GoSlice), RET #u; ∃ us : List w64, u ↦* us ∗ ownSliceCap w64 u (DFrac.own 1) ∗
        ⌜natNormalized us ∧ natValue us = natValue xs + 1⌝ }} := by
  iintro %Φ ⟨#Hpkg, #Ho, Hold, Hx, Hxc⟩ HΦ
  have no : natNormalized [W64 1] := by unfold natNormalized; decide
  unfold oldStorage
  icases Hold with (%he | ⟨Hs, Hsc⟩)
  · have h := wp_add x x one xs xs [W64 1] none (some DFrac.discard)
      (by simp [sameInput]) (by simp [sameInput]) nx no s he.1 he.2.1
    simp only [operand] at h
    wp_apply h $$ [Hx Hxc] as %u ⟨%us, Hu, Huc, -, -, -, %hn⟩
    · iframe Hx Hxc Ho
    iapply HΦ
    iexists us
    iframe
    ipureintro
    exact hn
  have h := wp_add s x one ws xs [W64 1] (some (DFrac.own 1)) (some DFrac.discard)
    (by simp [sameInput]) (by simp [sameInput]) nx no s rfl rfl
  simp only [operand] at h
  wp_apply h $$ [$Hs $Hsc $Hx $Ho] as %u ⟨%us, Hu, Huc, -, -, -, %hn⟩
  iapply HΦ
  iexists us
  iframe
  ipureintro
  exact hn

end Perennial.math.big
