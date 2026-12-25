/-
The proof of `time.quote`.
-/
module

public import Perennial.Spec.time.quote
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.unicode.utf8.DecodeLast

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.quote.wp_proof :
    time.quote.spec (GF := GF) (hG := hG) := by
  intro s hs
  wp_start
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hl
  wp_apply wp_slice_make3 (V := w8) (W64 1) (W64 (s.length : Int) + W64 2) ⟨by decide, by word⟩
    as %sl0 ⟨Hbuf, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap $$ Hcap
  ihave %Hlen0 := ownSlice_len _ _ _ $$ Hbuf
  rw [ite_eq_left (by have := Hlen0.1; simp only [List.length_replicate] at this; word)]
  wp_apply wp_store_slice_index $$ [Hbuf] with Hbuf
  · iframe
    ipureintro; decide
  ihave Hbuf : (∃ xs : List w8, sl0 ↦* xs : IProp GF) $$ [Hbuf]
  · iexists _; iexact Hbuf
  icases Hbuf with ⟨%xs0, Hbuf⟩
  wp_apply (wp_string_for_range_len s _ (fun _ => iprop(
      ∃ (sl : GoSlice) (xs : List w8) (cv : w32) (iv : w64),
        "buf" ∷ buf_ptr ↦ sl ∗ "Hbuf" ∷ sl ↦* xs ∗ "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
        "s" ∷ s_ptr ↦ s ∗ "c" ∷ c_ptr ↦ cv ∗ "i" ∷ i_ptr ↦ iv)))
    $$ [buf Hbuf Hcap s c i]
  · iexists _, _, _, _
    iframe
  · imodintro
    iintro %n %k %r %hk %- ⟨%sl, %xs, %cv, %iv, buf, Hbuf, Hcap, s, c, i⟩
    obtain ⟨hkl, hr⟩ := go.runes_mem s _ (List.mem_of_getElem? hk)
    simp only at hkl hr
    wp_auto
    wp_if_destruct
    rotate_left
    wp_if_destruct
    rotate_left
    · -- a printable ASCII character
      wp_join iprop(∃ (sl : GoSlice) (xs : List w8) (cv : w32),
          "buf" ∷ buf_ptr ↦ sl ∗ "Hbuf" ∷ sl ↦* xs ∗ "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
          "c" ∷ c_ptr ↦ cv)
        with [buf Hbuf Hcap c] as ⟨%sl1, %xs1, %cv1, buf, Hbuf, Hcap, c⟩
      · -- `"` is escaped
        wp_apply wp_slice_literal (V := w8) [_]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        try wp_auto
        wp_apply wp_slice_append $$ [Hbuf Hcap Hsl2] with %sl' ⟨Hbuf, Hcap, -⟩
        · iframe
        try wp_auto
        wp_join_done
      · wp_if_destruct
        · -- so is a backslash
          wp_apply wp_slice_literal (V := w8) [_]
          isplitr
          · ipureintro; rfl
          iintro %sl2 ⟨Hsl2, -⟩
          try wp_auto
          wp_apply wp_slice_append $$ [Hbuf Hcap Hsl2] with %sl' ⟨Hbuf, Hcap, -⟩
          · iframe
          try wp_auto
          wp_join_done
        · wp_join_done
      wp_apply wp_slice_literal (V := w8) [_]
      isplitr
      · ipureintro; rfl
      iintro %sl2 ⟨Hsl2, -⟩
      try wp_auto
      wp_apply wp_slice_append $$ [Hbuf Hcap Hsl2] with %sl' ⟨Hbuf, Hcap, -⟩
      · iframe
      try wp_auto
      iapply forRangePostcondition_do
      iexists _, _, _, _
      iframe
    all_goals
      wp_join iprop(∃ (w : Nat) (cv : w32), "width" ∷ width_ptr ↦ W64 (w : Int) ∗ "s" ∷ s_ptr ↦ s ∗
          "c" ∷ c_ptr ↦ cv ∗ "i" ∷ i_ptr ↦ W64 (k : Int) ∗ "%Hw" ∷ ⌜k + w ≤ s.length⌝)
        with [width s c i] as ⟨%w, %cv1, width, s, c, i, %Hw⟩
      · -- U+FFFD: one byte, or the three of its encoding
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        wp_if_destruct
        · rename_i Hlt
          have Hk3 : k + 3 ≤ s.length := by revert Hlt; word
          rw [ite_eq_left (by word)]
          try wp_auto
          wp_if_destruct
          · wp_join_done
            iexists 3, _; iframe
            ipureintro; exact Hk3
          · wp_join_done
            iexists 1, _; iframe
            ipureintro; omega
        · wp_join_done
          iexists 1, _; iframe
          ipureintro; omega
      · -- any other rune: the bytes it is encoded in
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        try wp_auto
        wp_join_done
        iexists (go.runeString (sint.Z r)).length, _; iframe
        ipureintro
        rw [hr]
        exact go.runeString_decode_le s k hkl (by rw [← hr]; exact Hif)
      -- the loop over the `w` bytes
      ihave HI : (∃ (sl : GoSlice) (xs : List w8) (j : Nat),
          "buf" ∷ buf_ptr ↦ sl ∗ "Hbuf" ∷ sl ↦* xs ∗ "Hcap" ∷ ownSliceCap w8 sl (DFrac.own 1) ∗
          "j" ∷ j_ptr ↦ W64 (j : Int) ∗ "%Hj" ∷ ⌜j ≤ w⌝ : IProp GF) $$ [buf Hbuf Hcap j]
      · iexists _, _, 0
        iframe
        ipureintro; omega
      wp_for HI
      wp_if_destruct
      · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
        have Hjw : j < w := by revert Hif; word
        have Hjl : k + j < s.length := by omega
        obtain ⟨b, Hb⟩ : ∃ b, s[k + j]? = some b := ⟨_, List.getElem?_eq_getElem Hjl⟩
        have Hk1 : sint.nat (W64 (k : Int) + W64 (j : Int)) = k + j := by word
        have Hk0 : 0 ≤ sint.Z (W64 (k : Int) + W64 (j : Int)) := by word
        wp_apply wp_string_to_bytes as %sl3 ⟨Hsl3, -⟩
        wp_apply wp_slice_append $$ [Hbuf Hcap Hsl3] with %sl4 ⟨Hbuf, Hcap, -⟩
        · iframe
        try wp_auto
        simp only [Hk1, Hk0, ↓reduceIte, Hb]
        try wp_auto
        simp only [strconv.lowerhex_get', strconv.lowerhex_idx_shr_w8_lo,
          strconv.lowerhex_idx_shr_w8_hi, ↓reduceIte]
        try wp_auto
        wp_apply wp_slice_literal (V := w8) [_]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        try wp_auto
        wp_apply wp_slice_append $$ [Hbuf Hcap Hsl2] with %sl' ⟨Hbuf, Hcap, -⟩
        · iframe
        try wp_auto
        simp only [Hk1, Hk0, ↓reduceIte, Hb]
        try wp_auto
        simp only [strconv.lowerhex_get', strconv.lowerhex_idx_and_w8_lo,
          strconv.lowerhex_idx_and_w8_hi, ↓reduceIte]
        try wp_auto
        wp_apply wp_slice_literal (V := w8) [_]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        try wp_auto
        wp_apply wp_slice_append $$ [Hbuf Hcap Hsl2] with %sl' ⟨Hbuf, Hcap, -⟩
        · iframe
        try wp_auto
        wp_for_post
        iframe
        iexists _, _, j + 1
        rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
        iframe
        ipureintro; omega
      · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
        try simp only [Hif, decide_false, ↓reduceIte, _root_.decide_true]
        iapply forRangePostcondition_do
        iexists _, _, _, _
        iframe
  · iintro ⟨%sl, %xs, %cv, %iv, buf, Hbuf, Hcap, s, c, i⟩
    wp_auto
    wp_apply wp_slice_literal (V := w8) [W8 34]
    isplitr
    · ipureintro; rfl
    iintro %sl2 ⟨Hsl2, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [Hbuf Hcap Hsl2] with %sl' ⟨Hbuf, Hcap, -⟩
    · iframe
    wp_auto
    wp_apply wp_bytes_to_string $$ Hbuf with -
    iapply HΦ
    itrivial

end proof

end Perennial
