/-
The proof of `math/big.Int.GobEncode`.
-/
module

public import Perennial.Spec.math.big.Int__GobEncode
public import Perennial.Spec.math.big.nat__bytes
public import Perennial.Proof.math.big.Encode
public import Perennial.Proof.math.big.WordBounds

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

theorem math.big.Int.GobEncode.wp_proof
    (wp_bytes : math.big.nat.bytes.spec (GF := GF) (hG := hG)) :
    math.big.Int.GobEncode.spec (GF := GF) (hG := hG) := fun p x => by
  wp_start as Hp
  wp_auto
  wp_if_destruct
  · iapply HΦ
    ipureintro
    rfl
  simp only [ite_eq_right Hif]
  iunfold ownInt at Hp
  icases Hp with ⟨%a, %ws, Hp, Hs, Hc, %hx, %hn, %hz⟩
  have he : (x.natAbs : _root_.Int) = natValue ws := by
    have := natValue_nonneg ws
    split at hx <;> omega
  ihave %hs := ownSlice_len $$ Hs
  ihave %hb := words_bound $$ Hs
  unfold maxAddr at hb
  wp_auto
  let n := 8 * ws.length
  have hl : sint.nat (W64 1 + a.abs'.len * W64 8) = n + 1 := by unfold n; rw [hs.1]; word
  have hfit : natValue ws < 256 ^ n := fits_words ws
  have hf : natValue ws < 256 ^ (n + 1) := by
    rw [Int.pow_succ]
    have := natValue_nonneg ws
    omega
  wp_apply wp_slice_make2 (V := w8) (W64 1 + a.abs'.len * W64 8) as %buf ⟨Hb, Hbc⟩
  · ipureintro; word
  wp_method_call
  wp_auto
  rw [hl, show zero_val w8 = W8 0 from rfl]
  wp_apply wp_bytes _ ws _ buf _ hf $$ [$Hs $Hb] as %i ⟨%bs, Hs, Hb, %hv⟩
  obtain ⟨ls, hv, hi, hib, hpad, hfirst⟩ := hv
  have hpos : 0 < sint.Z i := by
    apply Int.lt_of_not_ge
    intro h
    rw [show sint.nat i = 0 by word] at hfirst
    cases bs with
    | nil => simp at ls
    | cons c cs =>
      have lc : cs.length = n := by simpa using ls
      have h1 : 1 ≤ uint.Z c := by
        have hc : c ≠ W8 0 := by simpa using hfirst
        word
      rw [byteValue_cons, lc] at hv
      have := Int.mul_le_mul_of_nonneg_left h1 (show (0 : _root_.Int) ≤ 256 ^ n from Int.pow_nonneg (by decide))
      have := byteValue_nonneg cs
      omega
  ihave %lb := ownSlice_len $$ Hb
  ihave %wb := ownSlice_wf $$ Hb
  have hsign : a.neg' = decide (x < 0) := by
    cases hg : a.neg'
    · have := natValue_nonneg ws
      simp [hg] at hx
      simp [hx, Int.not_lt.mpr this]
    have := natValue_pos ws (fun h => by have := hz h; simp [hg] at this) hn
    simp [hg] at hx
    exact (decide_eq_true (by omega)).symm
  cases hg : a.neg' <;> wp_auto
  all_goals
    let header := if x < 0 then W8 3 else W8 2
    have hh : (if a.neg' then (W8 1 <<< W64 1 ||| W8 1) else W8 1 <<< W64 1) = header := by
      rw [hsign]; unfold header
      by_cases h : x < 0
      · rw [decide_eq_true h, ite_eq_left h]; rfl
      rw [decide_eq_false h, ite_eq_right h]; rfl
    rw [hg] at hh
    first
    | rw [show (W8 1 <<< W64 1 ||| W8 1) = header from hh]
    | rw [show (W8 1 <<< W64 1) = header from hh]
    have hidx : 0 ≤ sint.Z (i - W64 1) ∧ sint.Z (i - W64 1) < sint.Z buf.len := by word
    rw [ite_eq_left hidx]
    wp_apply wp_store_slice_index buf (sint.Z (i - W64 1)) bs header $$ [Hb] as Hb
    · iframe; ipureintro; word
    rw [ite_eq_left (by word)]
    wp_auto
    let j := sint.nat (i - W64 1)
    icases ownSlice_slice_with_cap (i - W64 1) buf.len buf (bs.set j header)
      ⟨hidx.1, Int.le_of_lt hidx.2, by omega⟩ $$ [$Hb $Hbc] with ⟨-, Hb, Hbc⟩
    have hj : j < bs.length := by unfold j; word
    have hd : subslice j (sint.nat buf.len) (bs.set j header) = header :: bs.drop (sint.nat i) := by
      unfold subslice
      rw [← lb.1, List.take_of_length_le (by simp), List.drop_eq_getElem_cons (by simp [hj]),
        List.getElem_set_self (by simpa using hj), List.drop_set_of_lt (by omega),
        show j + 1 = sint.nat i by unfold j; word]
    rw [hd]
    iapply HΦ
    isplitl [Hp Hs Hc]
    · unfold ownInt
      iexists a, ws
      iframe
      ipureintro
      exact ⟨hx, hn, hz⟩
    iexists header :: bs.drop (sint.nat i)
    iframe
    ipureintro
    exact ⟨_, rfl, (trim_zeros bs _ hpad).trans (hv.trans he.symm), by rw [List.head?_drop]; exact hfirst⟩

end proof

end Perennial
