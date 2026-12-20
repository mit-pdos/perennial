/-
The proof of `math/big.subVV_g`.
-/
module

public import Perennial.Spec.math.big.subVV_g
public import Perennial.Spec.math.bits.Sub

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

theorem math.big.subVV_g.wp_proof
    (wp_Sub : math.bits.Sub.spec (GF := GF) (hG := hG)) :
    math.big.subVV_g.spec (GF := GF) (hG := hG) := fun z x y zs xs ys dx dy hx hy ax ay => by
  wp_start as ⟨Hz, Hx, Hy⟩
  ihave %hz := ownSlice_len $$ Hz
  ihave %lx := otherWords_length z x zs xs dx hx hz.1 ax $$ Hx
  ihave %ly := otherWords_length z y zs ys dy hy hz.1 ay $$ Hy
  wp_auto
  rw [decide_eq_true hx]
  wp_auto
  rw [decide_eq_true hy]
  wp_auto
  rename_i gi_ptr
  irename : (gi_ptr ↦ zero_val w64 : IProp GF) => gi
  -- The processed prefix minus its outgoing borrow equals the difference of the
  -- corresponding input prefixes. Unprocessed words still hold the old values.
  ihave HI : (∃ (j k c : w64) (rs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ k ∗ "c" ∷ c_ptr ↦ c ∗ "Hz" ∷ z ↦* rs ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z z.len ∧ rs.length = zs.length ∧
        uint.Z c ≤ 1 ∧ (∀ n, sint.nat j ≤ n → rs[n]? = zs[n]?) ∧
        natValue (rs.take (sint.nat j)) - radix (sint.nat j) * uint.Z c =
          natValue (xs.take (sint.nat j)) - natValue (ys.take (sint.nat j))⌝ :
      IProp GF) $$ [i gi c Hz]
  · iexists W64 0, _, zero_val w64, zs
    iframe
    ipureintro
    exact ⟨by decide, hz.2, rfl, by decide, fun _ _ => rfl, rfl⟩
  wp_for HI
  wp_if_destruct
  · obtain ⟨hj, _, lr, hc, ht, hdiff⟩ := Hj
    let t := sint.nat j
    have hi : t < zs.length := by unfold t; rw [hz.1]; word
    have iz : t < rs.length := by omega
    have ix : t < xs.length := by omega
    have iy : t < ys.length := by omega
    let a := xs[t]
    let b := ys[t]
    have hz' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len := ⟨hj, Hif⟩
    rw [ite_eq_left hz']
    wp_apply wp_load_slice_index z (sint.Z j) rs _ rs[t] hj $$ [Hz] as Hz
    · iframe; ipureintro; exact List.getElem?_eq_getElem iz
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.len by rw [hx]; exact hz')]
    wp_apply wp_read_input z x rs xs dx _ a hj (List.getElem?_eq_getElem ix)
      (fun h => by rw [ax h]; exact ht t (Nat.le_refl _)) $$ [$Hz $Hx] as ⟨Hz, Hx⟩
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z y.len by rw [hy]; exact hz')]
    wp_apply wp_read_input z y rs ys dy _ b hj (List.getElem?_eq_getElem iy)
      (fun h => by rw [ay h]; exact ht t (Nat.le_refl _)) $$ [$Hz $Hy] as ⟨Hz, Hy⟩
    wp_apply wp_Sub a b c hc as %r %f %hf
    rw [ite_eq_left hz']
    wp_apply wp_store_slice_index z (sint.Z j) rs r $$ [Hz] as Hz
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists j + W64 1, j, f, rs.set t r
    iframe
    ipureintro
    rw [show sint.nat (j + W64 1) = t + 1 by unfold t; word]
    refine ⟨by word, by word, by simp [lr], hf.1, ?_, ?_⟩
    · intro n hn
      rw [List.getElem?_set_ne (by omega)]
      exact ht n (Nat.le_of_succ_le hn)
    · rw [natValue_store_step _ _ _ iz, natValue_take_step _ _ a (List.getElem?_eq_getElem ix),
        natValue_take_step _ _ b (List.getElem?_eq_getElem iy), radix_succ]
      have h := congrArg (fun v => radix t * v) hf.2
      change natValue (rs.take t) - radix t * uint.Z c =
        natValue (xs.take t) - natValue (ys.take t) at hdiff
      grind
  · obtain ⟨_, hj, lr, hc, _, hdiff⟩ := Hj
    have he : sint.nat j = zs.length := by rw [hz.1]; word
    rw [he, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)] at hdiff
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact ⟨hc, hdiff⟩

end proof

end Perennial
