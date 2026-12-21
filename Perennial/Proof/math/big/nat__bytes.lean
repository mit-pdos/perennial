/-
The proof of `math/big.nat.bytes`.
-/
module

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

theorem math.big.nat.bytes.wp_proof :
    math.big.nat.bytes.spec (GF := GF) (hG := hG) := fun s ws dq b n hfit => by
  wp_start as ⟨Hs, Hb⟩
  ihave %hs := ownSlice_len $$ Hs
  ihave %hb := ownSlice_len $$ Hb
  ihave %bound := words_bound s dq ws $$ Hs
  unfold maxAddr at bound
  rw [List.length_replicate] at hb
  have lb : (n : _root_.Int) = sint.Z b.len := by rw [hb.1]; word
  have ls : (ws.length : _root_.Int) = sint.Z s.len := by rw [hs.1]; word
  wp_auto
  rename_i out_ptr
  irename : (out_ptr ↦ b.len : IProp GF) => out
  ihave HI : (∃ (k pos d : w64) (bs : List w8),
      "i" ∷ i_ptr ↦ k ∗ "out" ∷ out_ptr ↦ pos ∗ "d" ∷ d_ptr ↦ d ∗ "Hb" ∷ b ↦* bs ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len ∧
        sint.Z pos = sint.Z b.len - 8 * sint.Z k ∧
        encodingState n (natValue ws) (8 * sint.nat k) (natValue (ws.drop (sint.nat k))) bs⌝ :
      IProp GF) $$ [i out d Hb]
  · iexists W64 0, b.len, zero_val w64, _
    iframe
    ipureintro
    exact ⟨by decide, hs.2, by word, encoding_start _ _⟩
  wp_for HI
  wp_if_destruct
  · obtain ⟨hk, _, hpos, henc⟩ := Hi
    have hidx : sint.nat k < ws.length := by word
    let w := ws[sint.nat k]
    let rest := natValue (ws.drop (sint.nat k + 1))
    rw [List.drop_eq_getElem_cons hidx, natValue] at henc
    rw [ite_eq_left (And.intro hk Hif)]
    wp_apply wp_load_slice_index s (sint.Z k) ws dq w hk $$ [Hs] as Hs
    · iframe; ipureintro; exact List.getElem?_eq_getElem hidx
    ihave HJ : (∃ (j p v : w64) (rs : List w8),
        "j" ∷ j_ptr ↦ j ∗ "out" ∷ out_ptr ↦ p ∗ "d" ∷ d_ptr ↦ v ∗ "Hb" ∷ b ↦* rs ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 8 ∧
          sint.Z p = sint.Z pos - sint.Z j ∧ uint.Z v < 256 ^ (8 - sint.nat j) ∧
          encodingState n (natValue ws) (8 * sint.nat k + sint.nat j)
            (uint.Z v + 256 ^ (8 - sint.nat j) * rest) rs⌝ : IProp GF) $$ [j out d Hb]
    · iexists W64 0, pos, w, bs
      iframe
      ipureintro
      refine ⟨by decide, by decide, by word, ?_, ?_⟩
      · rw [show 8 - sint.nat (W64 0) = 8 from rfl, show (256 : _root_.Int) ^ 8 = 2 ^ 64 by decide]; word
      rw [show sint.nat (W64 0) = 0 from rfl, Nat.add_zero, Nat.sub_zero, show (256 : _root_.Int) ^ 8 = 2 ^ 64 by decide]
      exact henc
    wp_for HJ
    wp_if_destruct
    · obtain ⟨hj, _, hp, hd, hstate⟩ := Hj
      let cnt := 8 * sint.nat k + sint.nat j
      let v' := v >>> W64 8
      let rem := uint.Z v' + 256 ^ (8 - (sint.nat j + 1)) * rest
      let a := W8 (uint.Z v)
      have hj' : sint.nat j < 8 := by word
      have he : 256 ^ (8 - sint.nat j) =
          (256 : _root_.Int) ^ (8 - (sint.nat j + 1)) * 256 := by
        rw [← Int.pow_succ, show (8 - (sint.nat j + 1)).succ = 8 - sint.nat j by omega]
      have hv' : uint.Z v' < 256 ^ (8 - (sint.nat j + 1)) := by
        rw [he] at hd
        have := byte_shift v
        have : 0 ≤ uint.Z (W8 (uint.Z v)) := by word
        unfold v'
        omega
      have hdec : uint.Z v + 256 ^ (8 - sint.nat j) * rest = uint.Z a + 256 * rem := by
        rw [he]
        unfold a rem v'
        have := byte_shift v
        grind
      rw [hdec] at hstate
      have hstep : sint.Z (p - W64 1) = sint.Z b.len - cnt - 1 := by unfold cnt; word
      wp_if_destruct
      · have hi : 0 ≤ sint.Z (p - W64 1) ∧ sint.Z (p - W64 1) < sint.Z b.len := by word
        rw [ite_eq_left hi]
        wp_apply wp_store_slice_index b (sint.Z (p - W64 1)) rs a $$ [Hb] as Hb
        · iframe; ipureintro; have := hstate.1; word
        wp_for_post
        iframe
        iexists j + W64 1, p - W64 1, v', rs.set (sint.nat (p - W64 1)) a
        iframe
        ipureintro
        rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
        refine ⟨by word, by word, by word, hv', ?_⟩
        rw [← Nat.add_assoc]
        exact encoding_write _ a hstate (by change sint.nat (p - W64 1) + cnt + 1 = n; word)
      have hr : 0 ≤ rem := by
        unfold rem
        exact Int.add_nonneg (by word) (Int.mul_nonneg (Int.pow_nonneg (by decide)) (natValue_nonneg _))
      have hcnt : n ≤ cnt := by word
      obtain ⟨hz, hnext⟩ := encoding_skip a hstate hcnt hfit hr
      rw [decide_eq_true hz]
      wp_auto
      wp_for_post
      iframe
      iexists j + W64 1, p - W64 1, v', rs
      iframe
      ipureintro
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word]
      refine ⟨by word, by word, by word, hv', ?_⟩
      rw [← Nat.add_assoc]
      exact hnext
    obtain ⟨_, hj, hp, hd, hstate⟩ := Hj
    have hj8 : sint.nat j = 8 := by word
    rw [hj8, Nat.sub_self, Int.pow_zero] at hd hstate
    have hv : uint.Z v = 0 := by word
    rw [hv, Int.zero_add, Int.one_mul] at hstate
    wp_for_post
    iframe
    iexists k + W64 1, p, v, rs
    iframe
    ipureintro
    refine ⟨by word, by word, by word, ?_⟩
    rw [show sint.nat (k + W64 1) = sint.nat k + 1 by word, Nat.mul_add, Nat.mul_one]
    exact hstate
  obtain ⟨_, hk, hpos, hlen, hpad, hv⟩ := Hi
  have hend : sint.nat k = ws.length := by word
  rw [hend, List.drop_length, natValue, Int.mul_zero, Int.add_zero] at hv
  -- The loop skips any leading zeros, including unused bytes of the top word.
  wp_if_destruct
  all_goals
    ihave HT : (∃ i : w64, "out" ∷ out_ptr ↦ i ∗
        "%Ht" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z b.len ∧
          ∀ j, j < sint.nat i → bs[j]? = some (W8 0)⌝ : IProp GF) $$ [out]
    · iexists _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      intro j hj
      exact hpad j (by word)
    wp_for HT
    obtain ⟨hi, hil, hz⟩ := Ht
    wp_if_destruct
    · have hij : sint.nat i < bs.length := by word
      obtain ⟨a, ha⟩ : ∃ a, bs[sint.nat i]? = some a := ⟨_, List.getElem?_eq_getElem hij⟩
      rw [ite_eq_left (And.intro hi Hif)]
      wp_apply wp_load_slice_index b (sint.Z i) bs _ a hi $$ [Hb] as Hb
      · iframe; ipureintro; exact ha
      rw [if_decide_bool_eq_true]
      by_cases he : a = W8 0
      · simp only [decide_eq_true he, ↓reduceIte]
        wp_auto
        wp_for_post
        iframe
        iexists i + W64 1
        iframe
        ipureintro
        refine ⟨by word, by word, ?_⟩
        intro j hj
        by_cases hj' : j = sint.nat i
        · rw [hj', ha, he]
        exact hz j (by word)
      simp only [decide_eq_false he, Bool.false_eq_true, _root_.decide_true, ↓reduceIte]
      wp_auto
      iapply HΦ
      iexists bs
      iframe
      ipureintro
      exact ⟨hlen, hv, hi, hil, hz, by rw [ha]; simpa using he⟩
    iapply HΦ
    iexists bs
    iframe
    ipureintro
    exact ⟨hlen, hv, hi, hil, hz, by rw [List.getElem?_eq_none (by word)]; simp⟩

end proof

end Perennial
