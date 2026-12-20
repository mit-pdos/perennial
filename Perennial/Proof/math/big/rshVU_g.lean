/-
The proof of `math/big.rshVU_g`.
-/
module

public import Perennial.Spec.math.big.rshVU_g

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

theorem math.big.rshVU_g.wp_proof :
    math.big.rshVU_g.spec (GF := GF) (hG := hG) := fun z x a zs xs extra dq s hx hl hp hs ha => by
  wp_start as ⟨Hz, Ha⟩
  ihave %hz := ownSlice_len $$ Hz
  wp_auto
  rw [decide_eq_true hx]
  wp_auto

  have hn : 0 < sint.Z z.len := by rw [hl, hz.1] at hp; word
  rw [decide_eq_false (show s ≠ W64 0 by word)]
  wp_auto
  rw [decide_eq_false (show z.len ≠ W64 0 by word)]
  wp_auto
  let t := W64 64 - s
  rw [shift_mask s hs.2, shift_mask t (by unfold t; word)]
  have hst : s.toNat + t.toNat = 64 := by unfold t; word
  rw [ite_eq_left (by word)]
  wp_apply wp_read_shift _ z x a zs xs extra zs dq (sint.Z (W64 0)) xs[0] (by decide)
    (List.getElem?_eq_getElem hp) ha (fun _ _ => rfl) $$ [$Hz $Ha] as ⟨Hz, Ha⟩
  let lo (w : w64) := uint.Z w % 2 ^ s.toNat
  -- The processed prefix includes the low bits of the next input word.
  ihave HI : (∃ (j : w64) (rs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "Hz" ∷ z ↦* rs ∗
      "%Hj" ∷ ⌜1 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z z.len ∧ rs.length = zs.length ∧
        (let k := sint.nat (j - W64 1)
         (∀ n, k ≤ n → rs[n]? = zs[n]?) ∧
         lo xs[0] + 2 ^ s.toNat * natValue (rs.take k) =
           natValue (xs.take k) + radix k * lo (xs[k]?.getD (W64 0)))⌝ :
      IProp GF) $$ [i Hz]
  · iexists W64 1, zs
    iframe
    ipureintro
    refine ⟨by decide, by word, rfl, fun _ _ => rfl, ?_⟩
    rw [show sint.nat (W64 1 - W64 1) = 0 from rfl]
    simp [List.getElem?_eq_getElem hp, natValue, radix]
  wp_for HI
  wp_if_destruct
  · obtain ⟨hj, _, lr, ht, he⟩ := Hj
    let k := sint.nat (j - W64 1)
    have hk : k + 1 = sint.nat j := by unfold k; word
    have hk' : k + 1 < xs.length := by rw [hk, hl, hz.1]; word
    have h0 : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    have h1 : xs[k+1]? = some xs[k+1] := List.getElem?_eq_getElem hk'
    rw [ite_eq_left (by word)]
    wp_apply wp_read_shift _ z x a zs xs extra rs dq (sint.Z (j - W64 1)) _ (by word) h0 ha ht
      $$ [$Hz $Ha] as ⟨Hz, Ha⟩
    rw [ite_eq_left (by word)]
    wp_apply wp_read_shift _ z x a zs xs extra rs dq (sint.Z j) xs[k+1] (by word)
      (by change xs[sint.nat j]? = _; rw [← hk]; exact h1) ha
      (fun n hn => ht n (by change sint.nat j ≤ n at hn; omega)) $$ [$Hz $Ha] as ⟨Hz, Ha⟩
    let w := (xs[k] >>> s) ||| (xs[k+1] <<< t)
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index z (sint.Z (j - W64 1)) rs w $$ [Hz] as Hz
    · iframe; ipureintro; rw [lr, hz.1]; unfold sint.nat; rw [Int.toNat_of_nonneg hz.2]; word
    wp_for_post
    iframe
    iexists j + W64 1, rs.set k w
    iframe
    ipureintro
    refine ⟨by word, by word, by simp [lr], ?_⟩
    rw [show sint.nat (j + W64 1 - W64 1) = k + 1 by rw [hk, BitVec.add_sub_cancel]]
    constructor
    · intro n hn
      rw [List.getElem?_set_ne (by omega)]
      exact ht n (by omega)
    rw [natValue_store_step _ _ _ (by omega), natValue_take_step _ _ _ h0, radix_succ, h1]
    rw [h0] at he
    have he' := shift_right_step xs[k] xs[k+1] s t hst
    simp only [Option.getD_some, lo, w] at he ⊢
    grind
  · obtain ⟨hj, hj', lr, ht, he⟩ := Hj
    have hjz : j = z.len := by word
    subst j
    let k := sint.nat (z.len - W64 1)
    have hk : k + 1 = xs.length := by unfold k; rw [hl, hz.1]; word
    have h0 : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    rw [ite_eq_left (by word)]
    wp_apply wp_read_shift _ z x a zs xs extra rs dq (sint.Z (z.len - W64 1)) _ (by word) h0 ha ht
      $$ [$Hz $Ha] as ⟨Hz, Ha⟩
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index z (sint.Z (z.len - W64 1)) rs (xs[k] >>> s) $$ [Hz] as Hz
    · iframe; ipureintro; rw [lr, hz.1]; unfold sint.nat; rw [Int.toNat_of_nonneg hz.2]; word
    iapply HΦ
    iexists rs.set k (xs[k] >>> s)
    iframe
    ipureintro
    rw [h0] at he
    simp only [Option.getD_some, lo] at he
    have hv := natValue_take_step xs k _ h0
    rw [hk, List.take_length] at hv
    have hw := natValue_store_step rs k (xs[k] >>> s) (by omega)
    rw [List.take_of_length_le (by simp; omega)] at hw
    have hlast := shift_split xs[k] s
    have heq : natValue xs = lo xs[0] + 2 ^ s.toNat * natValue (rs.set k (xs[k] >>> s)) := by
      unfold lo
      grind
    have hpos : (0 : _root_.Int) < 2 ^ s.toNat := Int.pow_pos (by decide)
    rw [heq, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt
      (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hpos), Int.zero_add]

end proof

end Perennial
