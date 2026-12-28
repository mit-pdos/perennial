/-
The proof of `bytes.Map`.
-/
module

public import Perennial.Spec.bytes.Map
public import Perennial.Spec.unicode.utf8.DecodeRune
public import Perennial.Spec.unicode.utf8.AppendRune
public import Perennial.Proof.strings.MapDefs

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

theorem bytes.Map.wp_proof
    (wp_DecodeRune : unicode.utf8.DecodeRune.spec (GF := GF) (hG := hG))
    (wp_AppendRune : unicode.utf8.AppendRune.spec (GF := GF) (hG := hG)) :
    bytes.Map.spec (GF := GF) (hG := hG) := by
  intro s bs dq m f R hf
  wp_start as ⟨Hs, #Hm, HR⟩
  ihave %Hlen := ownSlice_len $$ Hs
  ihave %Hwf := ownSlice_wf $$ Hs
  ihave #Hu : isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8 $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_slice_make3 (V := w8) (W64 0) s.len ⟨by decide, by word⟩ as %b0 ⟨Hb, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap b0 $$ Hcap
  try wp_auto
  -- the first `k` bytes of `s` are mapped to `out`
  ihave HI : (∃ (k : Nat) (b : GoSlice) (out : List w8), "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "b" ∷ b_ptr ↦ b ∗
      "Hb" ∷ b ↦* out ∗ "Hcap" ∷ ownSliceCap w8 b (DFrac.own 1) ∗ "Hs" ∷ s ↦*{dq} bs ∗ "HR" ∷ R ∗
      "%Hk" ∷ ⌜k ≤ bs.length ∧ strings.mapRunes f bs = out ++ strings.mapRunes f (bs.drop k)⌝ : IProp GF)
    $$ [i b Hb Hcap Hs HR]
  · iexists 0, b0, []
    iframe
    ipureintro; exact ⟨Nat.zero_le _, rfl⟩
  wp_for HI
  obtain ⟨hkl, hout⟩ := Hk
  wp_if_destruct
  · have hlt : k < bs.length := by word
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 (k : Int)) ∧ sint.Z (W64 (k : Int)) ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap from
      ⟨by word, by word, by word⟩)]
    try wp_auto
    icases (ownSlice_split_all (W64 (k : Int)) s dq bs ⟨by word, by word⟩).1 $$ Hs with ⟨Hs1, Hs2⟩
    rw [show sint.nat (W64 (k : Int)) = k by word]
    wp_apply wp_DecodeRune _ (bs.drop k) dq $$ [$Hs2] as %r %w ⟨Hs2, %Hw, %Hd⟩
    ihave Hs := (ownSlice_split_all (W64 (k : Int)) s dq bs ⟨by word, by word⟩).2 $$ [Hs1 Hs2]
    · rw [show sint.nat (W64 (k : Int)) = k by word]; iframe
    have hne : bs.drop k ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_drop, List.length_nil] at this; omega
    obtain ⟨hr, hw⟩ := Hd hne
    have hw1 : 1 ≤ sint.Z w ∧ sint.Z w ≤ (bs.drop k).length := by
      rcases Hw with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hne
      · exact h
    rw [List.length_drop] at hw1
    have hr0 : 0 ≤ sint.Z r := by
      have := unicode.utf8.decodeRune_valid (bs.drop k) 0 (List.length_pos_iff.2 hne)
      rw [← hr] at this; omega
    try wp_auto
    wp_apply Hm $$ %r HR as HR
    have hfr := hf r hr0
    have h0 : sint.Z (W32 0) = 0 := rfl
    wp_if_destruct
    rotate_left
    · exfalso; omega
    wp_apply wp_AppendRune b out (DFrac.own 1) (f r) $$ [$Hu $Hb $Hcap] as %b' ⟨Hb, Hcap, -⟩
    · ipureintro; exact DFrac.valid_own_one
    wp_for_post
    iframe
    iexists (k + sint.nat w), b', _
    rw [show W64 (((k + sint.nat w : Nat) : Int)) = W64 (k : Int) + w by word]
    iframe
    ipureintro
    refine ⟨by word, ?_⟩
    rw [hout, strings.mapRunes_cons f _ hne, ← hr, ← hw, List.drop_drop, List.append_assoc]
  · have hke : k = bs.length := by word
    subst hke
    rw [List.drop_length] at hout
    have hout' : strings.mapRunes f bs = out := by rw [hout]; exact List.append_nil _
    try wp_auto
    iapply HΦ
    rw [hout']
    iframe

end proof

end Perennial
