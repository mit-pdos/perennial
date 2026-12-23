/-
The proof of `internal.strconv.fmtF`.
-/
module

public import Perennial.Spec.internal.strconv.fmtF
public import Perennial.Golang.Theory.MinMax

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

theorem internal.strconv.fmtF.wp_proof :
    internal.strconv.fmtF.spec (GF := GF) (hG := hG) := by
  intro dst0 bs neg dv prec
  wp_start as ⟨Hb, Hcap, Hd⟩
  ihave Hb := appendedTo_refl dst0 bs $$ [$Hb $Hcap]
  wp_auto
  unfold internal.strconv.ownDigits
  icases Hd with ⟨%ds, Hds, %Hnd⟩
  ihave %Hl := ownSlice_len _ _ _ $$ Hds
  ihave %Hw := ownSlice_wf _ _ _ $$ Hds
  -- the sign
  wp_join iprop(∃ d : GoSlice, "dst" ∷ dst_ptr ↦ d ∗ "Hb" ∷ appendedTo dst0 bs d)
    with [dst Hb] as ⟨%d1, dst, Hb⟩
  · wp_apply wp_slice_literal (l := [W8 45])
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_append_appendedTo dst0 bs $$ [$Hb $Hsl] as %d' ⟨Hb, -⟩
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
  -- the integer part, padded with zeros
  wp_join iprop(∃ d : GoSlice, "dst" ∷ dst_ptr ↦ d ∗ "Hb" ∷ appendedTo dst0 bs d ∗
      "d" ∷ d_ptr ↦ dv ∗ "Hds" ∷ dv.d' ↦* ds)
    with [dst Hb d Hds] as ⟨%d2, dst, Hb, d, Hds⟩
  · wp_apply wp_min_int
    have hm : 0 ≤ sint.Z (if sint.Z dv.nd' < sint.Z dv.dp' then dv.nd' else dv.dp') ∧
        sint.Z (if sint.Z dv.nd' < sint.Z dv.dp' then dv.nd' else dv.dp') ≤ sint.Z dv.d'.len := by
      split <;> word
    generalize (if sint.Z dv.nd' < sint.Z dv.dp' then dv.nd' else dv.dp') = m at *
    rw [ite_eq_left ⟨by word, by word, by word⟩]
    ihave ⟨Hp1, Hp2, Hp3⟩ :=
      (ownSlice_slice (V := w8) (W64 0) m _ _ _ ⟨by word, by word, by word⟩).1 $$ Hds
    wp_auto
    wp_apply wp_append_appendedTo dst0 bs $$ [$Hb $Hp2] as %d3 ⟨Hb, Hp2⟩
    ihave Hds : iprop(dv.d' ↦* ds) $$ [Hp1 Hp2 Hp3]
    · iapply (ownSlice_slice (V := w8) (W64 0) m dv.d' _ _ ⟨by word, by word, by word⟩).2
      isplitl [Hp1]
      · iexact Hp1
      isplitl [Hp2]
      · rw [show sint.nat (W64 0) = 0 from rfl]
        iexact Hp2
      iexact Hp3
    ihave IH : iprop(∃ (m : w64) (d : GoSlice), "m" ∷ m_ptr ↦ m ∗ "dst" ∷ dst_ptr ↦ d ∗
        "Hb" ∷ appendedTo dst0 bs d) $$ [m dst Hb]
    · iexists _, _
      iframe
    wp_for IH
    wp_if_destruct
    · wp_apply wp_slice_literal (l := [W8 48])
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      wp_apply wp_append_appendedTo dst0 bs $$ [$Hb $Hsl] as %d' ⟨Hb, -⟩
      wp_for_post
      iframe
      iexists _, _
      iframe
    · isplitr
      · ipureintro; trivial
      iexists _
      iframe
  · wp_apply wp_slice_literal (l := [W8 48])
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_append_appendedTo dst0 bs $$ [$Hb $Hsl] as %d' ⟨Hb, -⟩
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
  -- the fraction
  wp_if_destruct
  · wp_apply wp_slice_literal (l := [W8 46])
    isplitr
    · ipureintro; rfl
    iintro %sl ⟨Hsl, -⟩
    wp_auto
    wp_apply wp_append_appendedTo dst0 bs $$ [$Hb $Hsl] as %d' ⟨Hb, -⟩
    ihave IH : iprop(∃ (i : w64) (d : GoSlice), "i" ∷ i_ptr ↦ i ∗ "dst" ∷ dst_ptr ↦ d ∗
        "Hb" ∷ appendedTo dst0 bs d) $$ [i dst Hb]
    · iexists _, _
      iframe
    wp_for IH
    wp_if_destruct
    · wp_join iprop(∃ c : w8, "ch" ∷ ch_ptr ↦ c ∗ "d" ∷ d_ptr ↦ dv ∗ "Hds" ∷ dv.d' ↦* ds)
        with [ch d Hds j] as ⟨%c, ch, d, Hds⟩
      · wp_if_destruct
        · have hj : 0 ≤ sint.Z (dv.dp' + i) ∧ sint.Z (dv.dp' + i) < sint.Z dv.d'.len :=
            ⟨by word, by word⟩
          obtain ⟨c, hc⟩ : ∃ c, ds[sint.nat (dv.dp' + i)]? = some c :=
            ⟨_, List.getElem?_eq_getElem (by word)⟩
          rw [ite_eq_left hj]
          wp_apply wp_load_slice_index _ _ _ _ _ hj.1 $$ [$Hds] as Hds
          · ipureintro; exact hc
          isplitr
          · ipureintro; rfl
          iexists _
          iframe
        · isplitr
          · ipureintro; trivial
          iexists _
          iframe
      wp_apply wp_slice_literal (l := [c])
      isplitr
      · ipureintro; rfl
      iintro %sl ⟨Hsl, -⟩
      wp_auto
      wp_apply wp_append_appendedTo dst0 bs $$ [$Hb $Hsl] as %d' ⟨Hb, -⟩
      wp_for_post
      iframe
      iexists _, _
      iframe
    · iapply HΦ
      iexact Hb
  · iapply HΦ
    iexact Hb

end proof

end Perennial
