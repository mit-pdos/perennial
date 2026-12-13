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
  ihave %Hsl2l := ownSlice_len _ _ _ $$ Hsl2
  simp only [List.length_replicate] at Hsl2l
  have hF := slice_prefix_len (V := V) s s.cap
  rw [hF.1, List.length_append] at Hfl
  have hk : (sint.nat (n - (s.cap - s.len)) : Int) = sint.Z n - (sint.Z s.cap - sint.Z s.len) := by
    word
  have hxl : (xs.length : Int) = sint.Z s.len := by have := Hlen.1; word
  have hxv : xs.length + vs_cap.length = sint.nat s.cap := Hfl.1
  have hsl2 : sint.Z sl2.len = sint.Z n - (sint.Z s.cap - sint.Z s.len) := by
    have := Hsl2l.1; word
  -- `append(s[:cap(s)], make([]T, k)...)` with `k > 0` reallocates: its capacity is zero
  wp_bind (App (App (Val #(functions go.append [go.SliceType T]))
    (Val #(slice.slice s V (W64 0) s.cap))) (Val #sl2))
  iapply wp_slice_append_grow (V := V) (t := T) (slice.slice s V (W64 0) s.cap) sl2 _
    ⟨by rw [hF.1]; omega, by omega⟩ (by rw [hF.1, hF.2]; omega)
  iintro %nsl %Hoverflow Hnew Hnew_cap
  ihave %Hnl := ownSlice_len _ _ _ $$ Hnew
  ihave %Hzwf := ownSliceCapZero_wf _ _ $$ Hnew_cap
  simp only [List.length_replicate] at Hnl
  rw [hF.1] at Hoverflow Hnl
  rw [hF.1]
  have hN : sint.nat (s.cap + sl2.len) = sint.nat s.cap + sint.nat sl2.len := by word
  have hnl : nsl.len = s.cap + sl2.len := by word
  wp_apply wp_slice_copy nsl _ (slice.slice s V (W64 0) s.cap) (xs ++ vs_cap) (DFrac.own 1)
    $$ [Hnew Hfull] with %n' ⟨%Hn', Hnew, _⟩
  · iframe Hnew Hfull
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  have hL : (xs ++ vs_cap).take
        (List.replicate (sint.nat (s.cap + sl2.len)) (zero_val V)).length ++
      (List.replicate (sint.nat (s.cap + sl2.len)) (zero_val V)).drop (xs ++ vs_cap).length =
      xs ++ vs_cap ++ List.replicate (sint.nat sl2.len) (zero_val V) := by
    rw [List.length_replicate,
      List.take_of_length_le (l := xs ++ vs_cap) (i := sint.nat (s.cap + sl2.len))
        (by rw [List.length_append]; omega),
      List.drop_replicate, List.length_append]
    congr 2; omega
  rw [hL]
  icases (ownSlice_slice s.cap (s.cap + sl2.len) nsl _ _ ⟨by omega, by word, by word⟩).1 $$ Hnew
    with ⟨Hnew1, Hnew2, _⟩
  wp_apply +noauto wp_slice_copy _ _ sl2 _ (DFrac.own 1) $$ [Hnew2 Hsl2] with %n'' ⟨%Hn'', Hnew2, _⟩
  · iframe Hnew2 Hsl2
  have hcp : ∀ (a b : List V), a.length = b.length → b.take a.length ++ a.drop b.length = b := by
    intro a b h
    rw [h, List.take_length, List.drop_of_length_le (l := a) (i := b.length) (by omega),
      List.append_nil]
  have hsub : (subslice (sint.nat s.cap) (sint.nat (s.cap + sl2.len))
      (xs ++ vs_cap ++ List.replicate (sint.nat sl2.len) (zero_val V))).length =
      (List.replicate (sint.nat (n - (s.cap - s.len))) (zero_val V)).length := by
    simp only [subslice, List.length_drop, List.length_take, List.length_append,
      List.length_replicate]
    omega
  rw [hcp _ _ hsub]
  have h1 : (xs ++ vs_cap ++ List.replicate (sint.nat sl2.len) (zero_val V)).take (sint.nat s.cap) =
      xs ++ vs_cap := by
    have : (xs ++ vs_cap).length = sint.nat s.cap := by rw [List.length_append]; omega
    rw [← this, List.take_left]
  rw [h1]
  isplitl []
  · ipureintro; exact isPanic_intoVal _
  imodintro
  wp_auto
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z nsl.cap := by
    refine ⟨by word, by word, ?_⟩; rw [hnl] at Hzwf; word
  simp only [hb, and_self, ↓reduceIte]
  wp_auto
  -- the old elements up to `cap(s)`, then the zero capacity
  icases (ownSlice_split s.len nsl (DFrac.own 1) (xs ++ vs_cap) (W64 0) s.cap
    ⟨by word, by word, by omega⟩).1 $$ Hnew1 with ⟨Hxs, Hvs⟩
  have hk0 : sint.nat s.len - sint.nat (W64 0) = xs.length := by
    rw [Hlen.1]; rfl
  rw [hk0, List.take_left, List.drop_left]
  have ea := ownSliceCapZero_absorb (GF := GF) (V := V) s.cap nsl (DFrac.own 1)
    ⟨by omega, by rw [hnl]; word⟩
  rw [hnl, show sint.nat (s.cap + sl2.len - s.cap) = sint.nat (n - (s.cap - s.len)) by word] at ea
  ihave Hz := ea $$ [Hnew2 Hnew_cap]
  · iframe Hnew2 Hnew_cap
  ispecialize HΦ $$ %(slice.slice nsl V (W64 0) s.len)
  iapply HΦ
  iframe Hq Hxs
  have hS := slice_prefix_len (V := V) nsl s.len
  isplitl [Hvs Hz]
  · rw [ownSliceCapZeroFrom_unseal]; unfold ownSliceCapZeroFromDef
    rw [hS.1, hS.2, slice_slice_zero nsl s.len s.len s.cap (by omega),
      slice_slice_zero nsl s.len (W64 0) s.cap (by word)]
    isplitl []
    · ipureintro; rw [hnl] at Hzwf; refine ⟨by omega, by omega, ?_⟩; word
    isplitl [Hvs]
    · iexists vs_cap; iexact Hvs
    iexact Hz
  ipureintro
  rw [hS.1, hS.2]
  refine ⟨rfl, ?_⟩
  rw [hnl] at Hzwf
  word

end proof

end Perennial
