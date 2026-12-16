/-
The proof of `math/big.lehmerSimulate`.
-/
module

public import Perennial.Spec.math.big.lehmerSimulate
public import Perennial.Spec.math.big.nlz
public import Perennial.Proof.math.big.LeadingDigits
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

theorem math.big.lehmerSimulate.wp_proof
    (wp_nlz : math.big.nlz.spec (GF := GF) (hG := hG)) :
    math.big.lehmerSimulate.spec (GF := GF) (hG := hG) := fun p q x y hxy hy => by
  wp_start as ⟨Hp, Hq⟩
  unfold ownInt
  icases Hp with ⟨%a, %xs, Hp, Hx, Hxc, %hx⟩
  icases Hq with ⟨%b, %ys, Hq, Hy, Hyc, %hb⟩
  ihave %lx := ownSlice_len $$ Hx
  ihave %ly := ownSlice_len $$ Hy
  have vx : x = natValue xs := by
    have := natValue_nonneg xs
    have h := hx.1
    split at h <;> omega
  have vy : y = natValue ys := by
    have := natValue_nonneg ys
    have h := hb.1
    split at h <;> omega
  have le : ys.length ≤ xs.length := by
    apply Nat.le_of_not_gt
    intro h
    have := natValue_lt_of_length_lt xs ys hb.2.1 h
    omega
  have m2 : 2 ≤ ys.length := by
    have := (natValue_lt_word ys hb.2.1).2
    omega
  let k := xs.length - 2
  have lk : xs.length = k+2 := by unfold k; omega
  have nz : wordAt xs (k+1) ≠ 0 := by
    have hn := hx.2.1
    have he : xs ≠ [] := by intro h; simp [h] at lk
    rw [natNormalized, List.getLast?_eq_some_getLast he, List.getLast_eq_getElem] at hn
    rw [show k+1 = xs.length - 1 by omega, wordAt_eq _ _ (by omega)]
    exact fun h => hn (congrArg some h)
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index a.abs' (sint.Z (a.abs'.len - W64 1)) xs _ (wordAt xs (k+1))
    (by word) $$ [Hx] as Hx
  · iframe; ipureintro
    rw [show (sint.Z (a.abs'.len - W64 1)).toNat = k+1 by word,
      wordAt_eq _ _ (by omega)]
    exact List.getElem?_eq_getElem _
  wp_apply wp_nlz (wordAt xs (k+1)) as %s %hs
  rcases hs with ⟨h, -⟩ | hs
  · contradiction
  obtain ⟨digits, order⟩ := leading_pair xs ys k s lk le (by omega) hs.1 hs.2.2
  rw [← vx, ← vy] at digits
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index a.abs' (sint.Z (a.abs'.len - W64 1)) xs _ (wordAt xs (k+1))
    (by word) $$ [Hx] as Hx
  · iframe; ipureintro
    rw [show (sint.Z (a.abs'.len - W64 1)).toNat = k+1 by word,
      wordAt_eq _ _ (by omega)]
    exact List.getElem?_eq_getElem _
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index a.abs' (sint.Z (a.abs'.len - W64 2)) xs _ (wordAt xs k)
    (by word) $$ [Hx] as Hx
  · iframe; ipureintro
    rw [show (sint.Z (a.abs'.len - W64 2)).toNat = k by word,
      wordAt_eq _ _ (by omega)]
    exact List.getElem?_eq_getElem _
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ q ↦ b ∗
    b.abs' ↦* ys ∗ a2_ptr ↦ leadingDigit ys k s))) $$ [Hq Hy B a2 h n m]
  · wp_if_destruct
    · have he := of_decide_eq_true Hif.symm
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index b.abs' (sint.Z (a.abs'.len - W64 1)) ys _ (wordAt ys (k+1))
        (by word) $$ [Hy] as Hy
      · iframe; ipureintro
        rw [show (sint.Z (a.abs'.len - W64 1)).toNat = k+1 by word,
          wordAt_eq _ _ (by word)]
        exact List.getElem?_eq_getElem _
      wp_auto
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index b.abs' (sint.Z (a.abs'.len - W64 2)) ys _ (wordAt ys k)
        (by word) $$ [Hy] as Hy
      · iframe; ipureintro
        rw [show (sint.Z (a.abs'.len - W64 2)).toNat = k by word,
          wordAt_eq _ _ (by word)]
        exact List.getElem?_eq_getElem _
      wp_auto
      unfold leadingDigit
      iframe
      ipureintro; rfl
    have hn : a.abs'.len ≠ b.abs'.len := fun he => Hif (decide_eq_true he).symm
    wp_if_destruct
    · have he := of_decide_eq_true Hif.symm
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index b.abs' (sint.Z (a.abs'.len - W64 2)) ys _ (wordAt ys k)
        (by word) $$ [Hy] as Hy
      · iframe; ipureintro
        rw [show (sint.Z (a.abs'.len - W64 2)).toNat = k by word,
          wordAt_eq _ _ (by word)]
        exact List.getElem?_eq_getElem _
      wp_auto
      rw [leadingDigit, wordAt_zero ys (k+1) (by word)]
      simp
      iframe
    have hne : a.abs'.len ≠ b.abs'.len + W64 1 := fun he => Hif (decide_eq_true he).symm
    rw [leadingDigit, wordAt_zero ys (k+1) (by word), wordAt_zero ys k (by word)]
    simp
    iframe
  iintro %ret ⟨%he, Hq, Hy, a2⟩
  subst ret
  wp_auto

  let A := uint.Z (leadingDigit xs k s)
  let B := uint.Z (leadingDigit ys k s)
  ihave HI : (∃ (c d i u v j w t : w64) (e : Bool),
      "a1" ∷ a1_ptr ↦ c ∗ "a2" ∷ a2_ptr ↦ d ∗ "even" ∷ even_ptr ↦ e ∗
      "u0" ∷ u0_ptr ↦ i ∗ "u1" ∷ u1_ptr ↦ u ∗ "u2" ∷ u2_ptr ↦ v ∗
      "v0" ∷ v0_ptr ↦ j ∗ "v1" ∷ v1_ptr ↦ w ∗ "v2" ∷ v2_ptr ↦ t ∗
      "%state" ∷ ⌜LehmerState A B (uint.Z c) (uint.Z d) (uint.Z u) (uint.Z v)
        (uint.Z w) (uint.Z t) e⌝ ∗
      "%prev" ∷ ⌜j ≠ W64 0 → LehmerReduction x y (uint.Z i) (uint.Z u) (uint.Z j) (uint.Z w) e⌝ :
        IProp GF) $$ [a1 a2 even u0 u1 u2 v0 v1 v2]
  · iexists leadingDigit xs k s, leadingDigit ys k s, W64 0, W64 1, W64 0,
      W64 0, W64 0, W64 1, false
    unfold leadingDigit
    iframe
    isplitr
    · ipureintro; exact LehmerState.start order
    ipureintro; simp
  wp_for HI
  wp_if_destruct
  focus
    have hfit : A < 2^64 := by unfold A; word
    have sum := state.fits Hif (by word)
    have ord := state.ordered
    have hd := Int.lt_of_lt_of_le state.positive Hif
    by_cases test : uint.Z (w+t) ≤ uint.Z (c-d)
    · have guard : uint.Z w + uint.Z t ≤ uint.Z c - uint.Z d := by word
      rw [ite_eq_left (decide_eq_true test)]
      wp_auto
      rw [ite_eq_right (Int.ne_of_gt hd)]
      wp_auto
      rw [ite_eq_right (Int.ne_of_gt hd)]
      wp_auto
      wp_for_post
      iframe
      iexists d, c % d, u, v, u+c/d*v, w, t, w+c/d*t, !e
      iframe
      isplitr
      · ipureintro; exact (state.advance hfit hd).1
      ipureintro
      intro hn
      exact state.certify digits ⟨Hif, guard⟩ (by word) (by word) (by word) (by word)
    rw [ite_eq_right (by simp [test]), ite_eq_right (by simp [test])]
    wp_auto
  all_goals
    iapply HΦ
    isplitl [Hp Hx Hxc]
    · iexists a, xs
      iframe
      ipureintro; exact hx
    isplitl [Hq Hy Hyc]
    · iexists b, ys
      iframe
      ipureintro; exact hb
    ipureintro; exact prev


end proof

end Perennial
