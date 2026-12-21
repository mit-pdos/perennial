/-
The proof of `math/big.addMulVVWW_g`.
-/
module

public import Perennial.Spec.math.big.addMulVVWW_g
public import Perennial.Spec.math.big.mulAddWWW_g
public import Perennial.Proof.math.big.Product
public import Perennial.Spec.math.bits.Add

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

theorem math.big.addMulVVWW_g.wp_proof
    (wp_Add : math.bits.Add.spec (GF := GF) (hG := hG))
    (wp_mulAddWWW_g : math.big.mulAddWWW_g.spec (GF := GF) (hG := hG)) :
    math.big.addMulVVWW_g.spec (GF := GF) (hG := hG) := fun z x y zs xs ys dx dy m a hx hy ax ay => by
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
  -- The processed prefix plus its outgoing carry equals the product of the
  -- input prefix and m plus the addends. Unprocessed words still hold the old values.
  ihave HI : (∃ (j k c : w64) (rs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "gi" ∷ gi_ptr ↦ k ∗ "c" ∷ c_ptr ↦ c ∗ "Hz" ∷ z ↦* rs ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z z.len ∧ rs.length = zs.length ∧
        (∀ n, sint.nat j ≤ n → rs[n]? = zs[n]?) ∧
        natValue (rs.take (sint.nat j)) + radix (sint.nat j) * uint.Z c =
          natValue (xs.take (sint.nat j)) + natValue (ys.take (sint.nat j)) * uint.Z m + uint.Z a⌝ :
      IProp GF) $$ [i gi c Hz]
  · iexists W64 0, _, a, zs
    iframe
    ipureintro
    refine ⟨by decide, hz.2, rfl, fun _ _ => rfl, ?_⟩
    change (0 : _root_.Int) + 1 * uint.Z a = 0 + 0 * uint.Z m + uint.Z a
    simp
  wp_for HI
  wp_if_destruct
  · obtain ⟨hj, _, lr, ht, hsum⟩ := Hj
    let t := sint.nat j
    have hi : t < zs.length := by unfold t; rw [hz.1]; word
    have iz : t < rs.length := by omega
    have ix : t < xs.length := by omega
    have iy : t < ys.length := by omega
    let w := xs[t]
    let b := ys[t]
    have hz' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len := ⟨hj, Hif⟩
    rw [ite_eq_left hz']
    wp_apply wp_load_slice_index z (sint.Z j) rs _ rs[t] hj $$ [Hz] as Hz
    · iframe; ipureintro; exact List.getElem?_eq_getElem iz
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z y.len by rw [hy]; exact hz')]
    wp_apply wp_read_input z y rs ys dy _ b hj (List.getElem?_eq_getElem iy)
      (fun h => by rw [ay h]; exact ht t (Nat.le_refl _)) $$ [$Hz $Hy] as ⟨Hz, Hy⟩
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.len by rw [hx]; exact hz')]
    wp_apply wp_read_input z x rs xs dx _ w hj (List.getElem?_eq_getElem ix)
      (fun h => by rw [ax h]; exact ht t (Nat.le_refl _)) $$ [$Hz $Hx] as ⟨Hz, Hx⟩
    wp_apply wp_mulAddWWW_g b m w as %hi' %lo %hprod
    wp_apply wp_Add lo c (W64 0) (by decide) as %r %cc %hcc
    let f := cc + hi'
    have hf := product_carry b m w c hi' lo cc r hprod hcc.2
    rw [BitVec.add_comm hi'] at hf
    rw [ite_eq_left hz']
    wp_auto
    wp_apply wp_store_slice_index z (sint.Z j) rs r $$ [Hz] as Hz
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists j + W64 1, j, f, rs.set t r
    iframe
    ipureintro
    rw [show sint.nat (j + W64 1) = t + 1 by unfold t; word]
    refine ⟨by word, by word, by simp [lr], ?_, ?_⟩
    · intro n hn
      rw [List.getElem?_set_ne (by omega)]
      exact ht n (Nat.le_of_succ_le hn)
    · rw [natValue_store_step _ _ _ iz, natValue_take_step _ _ w (List.getElem?_eq_getElem ix),
        natValue_take_step _ _ b (List.getElem?_eq_getElem iy), radix_succ]
      grind
  · obtain ⟨_, hj, lr, _, hsum⟩ := Hj
    have he : sint.nat j = zs.length := by rw [hz.1]; word
    rw [he, List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.take_of_length_le (by omega)] at hsum
    iapply HΦ
    iexists rs
    iframe
    ipureintro
    exact hsum

end proof

end Perennial
