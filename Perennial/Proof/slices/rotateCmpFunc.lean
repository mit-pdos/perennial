/-
The proof of `slices.rotateCmpFunc`.
-/
module

public import Perennial.Spec.slices.rotateCmpFunc
public import Perennial.Spec.slices.swapRangeCmpFunc

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

theorem slices.rotateCmpFunc.wp_proof
    (wp_swapRangeCmpFunc : slices.swapRangeCmpFunc.spec (GF := GF) (hG := hG)) :
    slices.rotateCmpFunc.spec (GF := GF) (hG := hG) := by
  intro E _ _ Et _ data a m b cmp xs
  wp_start as H
  iNamed H
  wp_auto
  -- what remains is to rotate `[m-i, m)` and `[m, m+j)`
  ihave HI : (∃ (iv jv : w64) (xs1 : List E),
      "Hxs" ∷ data ↦* xs1 ∗
      "i" ∷ i_ptr ↦ iv ∗
      "j" ∷ j_ptr ↦ jv ∗
      "%Hi" ∷ ⌜0 < sint.Z iv ∧ sint.Z iv ≤ sint.Z m - sint.Z a⌝ ∗
      "%Hj" ∷ ⌜0 < sint.Z jv ∧ sint.Z jv ≤ sint.Z b - sint.Z m⌝ ∗
      "%Hl" ∷ ⌜xs1.length = xs.length⌝ ∗
      "%Hrem" ∷ ⌜∀ t : Nat, xs1[rotIdx (sint.nat m - sint.nat iv) (sint.nat m)
          (sint.nat m + sint.nat jv) t]? =
        xs[rotIdx (sint.nat a) (sint.nat m) (sint.nat b) t]?⌝ : IProp GF) $$ [Hxs i j]
  · iexists _, _, xs
    iframe
    ipureintro
    refine ⟨by word, by word, rfl, fun t => ?_⟩
    rw [show sint.nat m - sint.nat (m - a) = sint.nat a by word,
      show sint.nat m + sint.nat (b - m) = sint.nat b by word]
  wp_for HI
  by_cases Hij : iv = jv
  · -- `i == j`: the last exchange
    subst Hij
    simp only [_root_.decide_true, Bool.not_true]
    cleanup_bool_decide
    wp_auto
    wp_apply wp_swapRangeCmpFunc data (m - iv) m iv cmp xs1 $$ [Hxs] with %xs2 ⟨Hxs, %Hswap⟩
    · iframe Hxs; iframe #; ipureintro; word
    iapply HΦ
    iframe Hxs
    ipureintro
    refine ⟨Hswap.1.trans Hl, fun t => ?_⟩
    rw [← Hrem, Hswap.2]
    congr 1
    have e1 : sint.nat (m - iv) = sint.nat m - sint.nat iv := by word
    have e2 : sint.nat iv ≤ sint.nat m := by word
    rw [e1]
    unfold swapIdx rotIdx
    (repeat' split) <;> omega
  · simp only [Hij, decide_false, Bool.not_false]
    cleanup_bool_decide
    wp_auto
    wp_if_destruct
    · wp_apply wp_swapRangeCmpFunc data (m - iv) m jv cmp xs1 $$ [Hxs] with %xs2 ⟨Hxs, %Hswap⟩
      · iframe Hxs; iframe #; ipureintro; word
      wp_for_post
      iframe
      iexists (iv - jv), jv, xs2
      iframe
      ipureintro
      refine ⟨by word, by word, Hswap.1.trans Hl, fun t => ?_⟩
      rw [← Hrem, Hswap.2]
      congr 1
      have e1 : sint.nat (m - iv) = sint.nat m - sint.nat iv := by word
      have e2 : sint.nat iv ≤ sint.nat m := by word
      have e3 : sint.nat (iv - jv) = sint.nat iv - sint.nat jv := by word
      have e4 : sint.nat jv < sint.nat iv := by word
      rw [e1, e3]
      unfold swapIdx rotIdx
      (repeat' split) <;> omega
    · have Hlt : sint.Z iv < sint.Z jv := by word
      wp_apply wp_swapRangeCmpFunc data (m - iv) (m + jv - iv) iv cmp xs1 $$ [Hxs]
        with %xs2 ⟨Hxs, %Hswap⟩
      · iframe Hxs; iframe #; ipureintro; word
      wp_for_post
      iframe
      iexists iv, (jv - iv), xs2
      iframe
      ipureintro
      refine ⟨by word, by word, Hswap.1.trans Hl, fun t => ?_⟩
      rw [← Hrem, Hswap.2]
      congr 1
      have e1 : sint.nat (m - iv) = sint.nat m - sint.nat iv := by word
      have e2 : sint.nat iv ≤ sint.nat m := by word
      have e3 : sint.nat (jv - iv) = sint.nat jv - sint.nat iv := by word
      have e4 : sint.nat iv < sint.nat jv := by word
      have e5 : sint.nat (m + jv - iv) = sint.nat m + sint.nat jv - sint.nat iv := by word
      rw [e1, e3, e5]
      unfold swapIdx rotIdx
      (repeat' split) <;> omega

end proof

end Perennial
