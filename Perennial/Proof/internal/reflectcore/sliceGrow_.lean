/-
The proof of `internal.reflectcore.sliceGrow`.
-/
module

public import Perennial.Spec.internal.reflectcore.sliceGrow_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.sliceGrow.wp_proof :
    internal.reflectcore.sliceGrow.spec (GF := GF) (hG := hG) := by
  intro V _ _ T _ q s xs n hn hgt hov
  wp_start as ⟨Hq, Hs, Hcap⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hs
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hs
  ihave %Hcwf := ownSliceCap_wf _ _ $$ Hcap
  wp_auto
  simp only [show (0 : Int) ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z s.cap ∧
    sint.Z s.cap ≤ sint.Z s.cap from ⟨by word, by word, Int.le_refl _⟩, ↓reduceIte]
  icases ownSlice_slice_into_capacity (W64 0) s.cap s xs $$ [Hs Hcap] with
    ⟨%vs_cap, H0, Hfull, Hcap⟩
  · iframe Hs Hcap; ipureintro; exact ⟨by word, by word, Hwf.2, Int.le_refl _⟩
  wp_auto
  wp_apply wp_slice_make2 (V := V) (n - (s.cap - s.len)) as %sl2 ⟨Hsl2, _⟩
  · ipureintro; word
  rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
  ihave %Hfl := ownSlice_len _ _ _ $$ Hfull
  simp only [slice.slice, List.length_append] at Hfl
  have hk : (sint.nat (n - (s.cap - s.len)) : Int) = sint.Z n - (sint.Z s.cap - sint.Z s.len) := by
    word
  wp_apply wp_slice_append (V := V) (slice.slice s V (W64 0) s.cap) (xs ++ vs_cap) sl2 _
    (DFrac.own 1) $$ [Hfull Hcap Hsl2] as %s' ⟨Hs', Hcap', _⟩
  · iframe
  ihave %Hlen' := ownSlice_len _ _ _ $$ Hs'
  ihave %Hcwf' := ownSliceCap_wf _ _ $$ Hcap'
  simp only [List.length_append, List.length_replicate] at Hlen'
  wp_auto
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s'.cap := by
    refine ⟨by word, by word, ?_⟩; word
  simp only [hb, and_self, ↓reduceIte]
  icases ownSlice_slice_with_cap (W64 0) s.len s' _ ⟨by word, by word, by word⟩ $$ [Hs' Hcap'] with
    ⟨_, Hs'', Hcap''⟩
  · iframe
  wp_auto
  have hsub : subslice (sint.nat (W64 0)) (sint.nat s.len)
      (xs ++ vs_cap ++ List.replicate (sint.nat (n - (s.cap - s.len))) (zero_val V)) = xs := by
    rw [show sint.nat (W64 0) = 0 from rfl, subslice_def, List.drop_zero, List.append_assoc,
      List.take_append_of_le_length (by omega), ← Hlen.1, List.take_length]
  rw [hsub]
  ispecialize HΦ $$ %(slice.slice s' V (W64 0) s.len)
  iapply HΦ
  iframe Hq Hs'' Hcap''
  ipureintro
  simp only [slice.slice]
  constructor
  · word
  · have hfl : (xs.length : Int) + vs_cap.length = sint.Z s.cap := by
      have := Hfl.1; word
    have hxl : (xs.length : Int) = sint.Z s.len := by have := Hlen.1; word
    have hsl : sint.Z s'.len = xs.length + vs_cap.length + (sint.Z n - (sint.Z s.cap - sint.Z s.len)) := by
      have := Hlen'.1; word
    have : sint.Z (s'.cap - W64 0) = sint.Z s'.cap := by word
    omega

end proof

end Perennial
