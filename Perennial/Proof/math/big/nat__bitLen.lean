/-
The proof of `math/big.nat.bitLen`.
-/
module

public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Proof.math.big.Length
public import Perennial.Proof.math.big.WordBounds
public import Perennial.Spec.math.bits.Len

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

theorem math.big.nat.bitLen.wp_proof
    (wp_Len : math.bits.Len.spec (GF := GF) (hG := hG)) :
    math.big.nat.bitLen.spec (GF := GF) (hG := hG) := fun s ws dq hn => by
  wp_start as Hs
  ihave %hl := ownSlice_len $$ Hs
  ihave %hb := words_bound s dq ws $$ Hs
  unfold maxAddr at hb
  have hlen : (ws.length : _root_.Int) = sint.Z s.len := by rw [hl.1]; word
  wp_auto
  wp_if_destruct
  · let j := sint.nat (s.len - W64 1)
    have hj : j + 1 = ws.length := by unfold j; rw [hl.1]; word
    have hi : j < ws.length := by omega
    let v := ws[j]
    have hs : ws = ws.take j ++ [v] := by
      rw [← List.take_succ_eq_append_getElem hi, hj, List.take_length]
    have hv0 : v ≠ W64 0 := by
      rw [natNormalized, hs, List.getLast?_concat] at hn
      exact fun he => hn (congrArg some he)
    rw [ite_eq_left (show 0 ≤ sint.Z (s.len - W64 1) ∧ sint.Z (s.len - W64 1) < sint.Z s.len by word)]
    wp_apply wp_load_slice_index s (sint.Z (s.len - W64 1)) ws dq v (by word) $$ [Hs] as Hs
    · iframe; ipureintro; exact List.getElem?_eq_getElem hi
    wp_apply wp_Len (fillTop v) as %l %ht
    have h := magnitude_length (ws.take j) v (uint.nat l) (top_length v hv0 _ ht.2.1 ht.2.2.1)
    rw [← hs, List.length_take, Nat.min_eq_left (by omega)] at h
    iapply HΦ
    iframe
    ipureintro
    have hp := natValue_pos ws (by intro he; simp [he] at hi) hn
    have he := bit_length_log _ _ hp h
    rw [ite_eq_right (by omega)]
    have hj' : j = sint.nat (s.len - W64 1) := rfl
    word
  · have he : ws = [] := List.eq_nil_of_length_eq_zero (by rw [hl.1]; word)
    iapply HΦ
    iframe
    ipureintro
    rw [he, natValue, ite_eq_left rfl]
    rfl

end proof

end Perennial
