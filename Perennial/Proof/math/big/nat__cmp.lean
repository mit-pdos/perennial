/-
The proof of `math/big.nat.cmp`.
-/
module

public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Proof.math.big.Compare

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

theorem math.big.nat.cmp.wp_proof :
    math.big.nat.cmp.spec (GF := GF) (hG := hG) := fun x y xs ys dx dy hnx hny => by
  wp_start as ⟨Hx, Hy⟩
  ihave %hx := ownSlice_len $$ Hx
  ihave %hy := ownSlice_len $$ Hy
  have lx : (xs.length : _root_.Int) = sint.Z x.len := by rw [hx.1]; word
  have ly : (ys.length : _root_.Int) = sint.Z y.len := by rw [hy.1]; word
  wp_auto
  by_cases he : x.len = y.len
  case neg =>
    rw [decide_eq_false he]
    wp_auto
    by_cases hlt : sint.Z x.len < sint.Z y.len
    · have h := natValue_lt_of_length_lt xs ys (hny (by omega)) (by omega)
      rw [decide_eq_true hlt, Int.sign_eq_neg_one_of_neg (by omega)]
      wp_auto
      iapply HΦ
      iframe
    have hgt : sint.Z y.len < sint.Z x.len := by word
    have h := natValue_lt_of_length_lt ys xs (hnx (by omega)) (by omega)
    rw [decide_eq_false hlt, Int.sign_eq_one_of_pos (by omega)]
    wp_auto
    rw [decide_eq_true hgt]
    wp_auto
    iapply HΦ
    iframe
  rw [decide_eq_true he]
  wp_auto
  by_cases hz : x.len = W64 0
  · have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hx.1, hz]; rfl)
    have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (by rw [hy.1, ← he, hz]; rfl)
    rw [decide_eq_true hz]
    wp_auto
    simp only [he, Int.lt_irrefl, decide_false, hx0, hy0, Int.sub_self, Int.sign_zero]
    wp_auto
    simp only [Int.lt_irrefl, decide_false]
    wp_auto
    rw [show zero_val w64 = W64 0 from rfl]
    iapply HΦ
    iframe
  rw [decide_eq_false hz]
  wp_auto
  ihave HI : (∃ j : w64, "i" ∷ i_ptr ↦ j ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.len ∧
        natValue xs - natValue ys =
          natValue (xs.take (sint.nat j + 1)) - natValue (ys.take (sint.nat j + 1))⌝ :
      IProp GF) $$ [i]
  · iexists (x.len - W64 1)
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    have h : sint.nat (x.len - W64 1) + 1 = xs.length := by rw [hx.1]; word
    rw [h, List.take_length, show xs.length = ys.length by rw [hx.1, hy.1, he], List.take_length]
  wp_for HI
  have bx : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.len := ⟨Hj.1, Hj.2.1⟩
  have by' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z y.len := he ▸ bx
  have ix : sint.nat j < xs.length := by rw [hx.1]; word
  have iy : sint.nat j < ys.length := by rw [hy.1]; word
  let u := xs[sint.nat j]
  let v := ys[sint.nat j]
  have hu : xs[(sint.Z j).toNat]? = some u := List.getElem?_eq_getElem ix
  have hv : ys[(sint.Z j).toNat]? = some v := List.getElem?_eq_getElem iy
  have hl : (xs.take (sint.nat j)).length = (ys.take (sint.nat j)).length := by
    simp only [List.length_take]; omega
  have hd : natValue xs - natValue ys =
      natValue (xs.take (sint.nat j) ++ [u]) - natValue (ys.take (sint.nat j) ++ [v]) := by
    rw [Hj.2.2, List.take_succ_eq_append_getElem ix, List.take_succ_eq_append_getElem iy]
  wp_if_destruct
  rw [ite_eq_left bx]
  wp_apply wp_load_slice_index x (sint.Z j) xs dx u bx.1 $$ [Hx] as Hx
  · iframe; ipureintro; exact hu
  rw [ite_eq_left by']
  wp_apply wp_load_slice_index y (sint.Z j) ys dy v by'.1 $$ [Hy] as Hy
  · iframe; ipureintro; exact hv
  rw [if_decide_bool_eq_true]
  by_cases huv : u = v
  · simp only [decide_eq_true huv, ↓reduceIte]
    wp_auto
    wp_for_post
    iframe
    iexists (j - W64 1)
    iframe
    ipureintro
    refine ⟨by word, by word, ?_⟩
    rw [hd, huv, natValue_cancel_high _ _ _ hl, show sint.nat (j - W64 1) + 1 = sint.nat j by word]
  simp only [decide_eq_false huv, Bool.false_eq_true, _root_.decide_true, ↓reduceIte]
  wp_auto
  all_goals
    have stop : u = v → sint.nat j = 0 := by
      intro heq
      first | exact absurd heq huv | word
    rw [ite_eq_left bx]
    wp_apply wp_load_slice_index x (sint.Z j) xs dx u bx.1 $$ [Hx] as Hx
    · iframe; ipureintro; exact hu
    rw [ite_eq_left by']
    wp_apply wp_load_slice_index y (sint.Z j) ys dy v by'.1 $$ [Hy] as Hy
    · iframe; ipureintro; exact hv
    by_cases hlt : uint.Z u < uint.Z v
    · have h := natValue_lt_high _ _ u v hl hlt
      rw [decide_eq_true hlt, Int.sign_eq_neg_one_of_neg (by omega)]
      wp_auto
      iapply HΦ
      iframe
    rw [decide_eq_false hlt]
    wp_auto
    rw [ite_eq_left bx]
    wp_apply wp_load_slice_index x (sint.Z j) xs dx u bx.1 $$ [Hx] as Hx
    · iframe; ipureintro; exact hu
    rw [ite_eq_left by']
    wp_apply wp_load_slice_index y (sint.Z j) ys dy v by'.1 $$ [Hy] as Hy
    · iframe; ipureintro; exact hv
    by_cases hgt : uint.Z v < uint.Z u
    · have h := natValue_lt_high _ _ v u hl.symm hgt
      rw [decide_eq_true hgt, Int.sign_eq_one_of_pos (by omega)]
      wp_auto
      iapply HΦ
      iframe
    have huv' : u = v := by word
    have hd0 : natValue xs - natValue ys = 0 := by rw [hd, stop huv', huv']; simp
    rw [decide_eq_false hgt, hd0, Int.sign_zero]
    wp_auto
    rw [show zero_val w64 = W64 0 from rfl]
    iapply HΦ
    iframe

end proof

end Perennial
