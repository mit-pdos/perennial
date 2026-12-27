/-
The proof of `slices.stableCmpFunc`.
-/
module

public import Perennial.Spec.slices.stableCmpFunc
public import Perennial.Spec.slices.insertionSortCmpFunc
public import Perennial.Spec.slices.symMergeCmpFunc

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

theorem slices.stableCmpFunc.wp_proof
    (wp_insertionSortCmpFunc : slices.insertionSortCmpFunc.spec (GF := GF) (hG := hG))
    (wp_symMergeCmpFunc : slices.symMergeCmpFunc.spec (GF := GF) (hG := hG)) :
    slices.stableCmpFunc.spec (GF := GF) (hG := hG) := by
  intro E _ _ Et _ R _ D data n cmp xs
  wp_start as H
  iNamed H
  wp_auto
  ipersist n
  ipersist cmp
  ipersist data
  -- sort the blocks of 20 elements
  ihave HI : (∃ (av bv : w64) (xs1 : List E),
      "a" ∷ a_ptr ↦ av ∗
      "b" ∷ b_ptr ↦ bv ∗
      "Hxs" ∷ data ↦* xs1 ∗
      "%Hab" ∷ ⌜0 ≤ sint.Z av ∧ sint.Z av ≤ sint.Z n ∧ sint.Z bv = sint.Z av + 20⌝ ∗
      "%Hdvd" ∷ ⌜20 ∣ sint.nat av⌝ ∗
      "%Hblk" ∷ ⌜∀ st : Nat, 20 ∣ st → st < sint.nat av → IsSortedSeg R xs1 st (st + 20)⌝ ∗
      "%Hp" ∷ ⌜xs ≡ₚ xs1⌝ ∗
      "%Hst" ∷ ⌜StableSame R xs xs1⌝ : IProp GF) $$ [a b Hxs]
  · iexists _, _, xs
    iframe
    ipureintro
    exact ⟨by word, by decide, fun st _ h => absurd h (by word), List.Perm.refl _,
      stableSame_refl R _⟩
  wp_for HI
  have Hl := Hp.length_eq
  wp_if_destruct
  · wp_apply wp_insertionSortCmpFunc.2 R D data av bv cmp xs1 $$ [Hxs]
      with %xs2 ⟨Hxs, %Hp2, %Hs2, %Ho2, %Hst2⟩
    · iframe Hxs; iframe #; ipureintro; exact ⟨perm_forall Hp HD, by word⟩
    wp_for_post
    iframe
    iexists bv, (bv + W64 20), xs2
    iframe
    ipureintro
    have eb : sint.nat bv = sint.nat av + 20 := by word
    refine ⟨by word, by omega, fun st hd h => ?_, Hp.trans Hp2, Hst.trans Hst2⟩
    rw [eb] at h Hs2
    rcases dvd_lt_add Hdvd hd h with h' | h'
    · subst h'; exact Hs2
    · exact isSortedSeg_outside R Ho2 (Or.inl h') (Hblk st hd (by omega))
  wp_apply wp_insertionSortCmpFunc.2 R D data av n cmp xs1 $$ [Hxs]
    with %xs2 ⟨Hxs, %Hp2, %Hs2, %Ho2, %Hst2⟩
  · iframe Hxs; iframe #; ipureintro; exact ⟨perm_forall Hp HD, by word⟩
  have Hblocks : ∀ st : Nat, 20 ∣ st → st < sint.nat n →
      IsSortedSeg R xs2 st (min (st + 20) (sint.nat n)) := by
    intro st hd h
    rcases dvd_lt_add Hdvd hd (by word) with h' | h'
    · subst h'
      rw [Nat.min_eq_right (by word)]
      exact Hs2
    · rw [Nat.min_eq_left (by word)]
      exact isSortedSeg_outside R Ho2 (Or.inl h') (Hblk st hd (by omega))
  have Hp' := Hp.trans Hp2
  have Hst' := Hst.trans Hst2
  clear Hblk Hs2 Ho2 Hp Hp2 Hst Hst2 Hdvd Hab Hif Hl
  -- merge the sorted blocks in pairs, doubling their size
  ihave HI : (∃ (bs av bv : w64) (xs1 : List E),
      "blockSize" ∷ blockSize_ptr ↦ bs ∗
      "a" ∷ a_ptr ↦ av ∗
      "b" ∷ b_ptr ↦ bv ∗
      "Hxs" ∷ data ↦* xs1 ∗
      "%Hbs" ∷ ⌜0 < sint.Z bs⌝ ∗
      "%Hbs5" ∷ ⌜5 ∣ sint.nat bs⌝ ∗
      "%Hblk" ∷ ⌜∀ st : Nat, sint.nat bs ∣ st → st < sint.nat n →
        IsSortedSeg R xs1 st (min (st + sint.nat bs) (sint.nat n))⌝ ∗
      "%Hp" ∷ ⌜xs ≡ₚ xs1⌝ ∗
      "%Hst" ∷ ⌜StableSame R xs xs1⌝ : IProp GF) $$ [blockSize a b Hxs]
  · iexists _, _, _, xs2
    iframe
    ipureintro
    exact ⟨by decide, by decide, Hblocks, Hp', Hst'⟩
  clear Hblocks Hp' Hst'
  wp_for HI
  wp_if_destruct
  · have H2bs : sint.nat (W64 2 * bs) = 2 * sint.nat bs := by word
    have Hbn : sint.nat bs < sint.nat n := by word
    have Hbs0 : 0 < sint.nat bs := by word
    ihave HJ : (∃ (av bv : w64) (xs3 : List E),
        "a" ∷ a_ptr ↦ av ∗
        "b" ∷ b_ptr ↦ bv ∗
        "Hxs" ∷ data ↦* xs3 ∗
        "%Hab" ∷ ⌜0 ≤ sint.Z av ∧ sint.Z av ≤ sint.Z n ∧
          sint.Z bv = sint.Z av + 2 * sint.Z bs⌝ ∗
        "%Hdvd" ∷ ⌜2 * sint.nat bs ∣ sint.nat av⌝ ∗
        "%Hdone" ∷ ⌜∀ st : Nat, 2 * sint.nat bs ∣ st → st < sint.nat av →
          IsSortedSeg R xs3 st (st + 2 * sint.nat bs)⌝ ∗
        "%Htodo" ∷ ⌜∀ st : Nat, sint.nat bs ∣ st → sint.nat av ≤ st → st < sint.nat n →
          IsSortedSeg R xs3 st (min (st + sint.nat bs) (sint.nat n))⌝ ∗
        "%Hp3" ∷ ⌜xs ≡ₚ xs3⌝ ∗
        "%Hst3" ∷ ⌜StableSame R xs xs3⌝ : IProp GF) $$ [a b Hxs]
    · iexists _, _, xs1
      iframe
      ipureintro
      refine ⟨by word, ⟨0, by simp⟩, fun st _ h => absurd h (by word),
        fun st hd _ h => Hblk st hd h, Hp, Hst⟩
    clear Hblk Hp Hst
    wp_for HJ
    have Hl := Hp3.length_eq
    have Hda : sint.nat bs ∣ sint.nat av := Nat.dvd_trans ⟨2, by omega⟩ Hdvd
    have ebs : sint.nat (av + bs) = sint.nat av + sint.nat bs := by word
    have ebv : sint.nat bv = sint.nat av + 2 * sint.nat bs := by word
    have Hdm : sint.nat bs ∣ sint.nat av + sint.nat bs := (Nat.dvd_add_right Hda).2 ⟨1, by omega⟩
    wp_if_destruct
    · have Hbvn : sint.nat bv ≤ sint.nat n := by word
      wp_apply wp_symMergeCmpFunc R D data av (av + bs) bv cmp xs3 $$ [Hxs]
        with %xs4 ⟨Hxs, %Hp4, %Hs4, %Ho4, %Hst4⟩
      · iframe Hxs; iframe #; ipureintro
        refine ⟨perm_forall Hp3 HD, by word, ?_, ?_⟩
        · have := Htodo _ Hda (Nat.le_refl _) (by omega)
          rwa [Nat.min_eq_left (by omega), ← ebs] at this
        · have := Htodo _ Hdm (by omega) (by omega)
          rwa [Nat.min_eq_left (by omega), ← ebs,
            show sint.nat (av + bs) + sint.nat bs = sint.nat bv by omega] at this
      wp_for_post
      iframe
      iexists bv, (bv + W64 2 * bs), xs4
      iframe
      ipureintro
      have Hov : sint.Z bv + 2 * sint.Z bs < 2 ^ 63 := by
        have h5 : 5 ∣ sint.nat av := Nat.dvd_trans Hbs5 Hda
        have h1 : 2 * sint.nat bs ≤ sint.nat n := by omega
        have h2 : sint.nat n ≤ 2 ^ 62 := by word
        have : sint.nat bv + 2 * sint.nat bs ≠ 2 ^ 63 := by omega
        word
      refine ⟨by word, ?_, fun st hd h => ?_, fun st hd h1 h2 => ?_, Hp3.trans Hp4,
        Hst3.trans Hst4⟩
      · rw [ebv]; exact (Nat.dvd_add_right Hdvd).2 ⟨1, by omega⟩
      · rw [ebv] at h Hs4
        rcases dvd_lt_add Hdvd hd h with h' | h'
        · subst h'; exact Hs4
        · exact isSortedSeg_outside R Ho4 (Or.inl h') (Hdone st hd (by omega))
      · exact isSortedSeg_outside R Ho4 (Or.inr h1) (Htodo st hd (by omega) h2)
    -- the last, shorter, block or pair of blocks
    wp_bind (if: _ then _ else _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (xs4 : List E),
        "a" ∷ a_ptr ↦ av ∗
        "Hxs" ∷ data ↦* xs4 ∗
        "%Hp4" ∷ ⌜xs3 ≡ₚ xs4⌝ ∗
        "%Hs4" ∷ ⌜IsSortedSeg R xs4 (sint.nat av) (sint.nat n)⌝ ∗
        "%Ho4" ∷ ⌜OutsideSame xs3 xs4 (sint.nat av) (sint.nat n)⌝ ∗
        "%Hst4" ∷ ⌜StableSame R xs3 xs4⌝))) $$ [a m Hxs]
    · have Hnb : sint.nat n < sint.nat bv := by word
      wp_if_destruct
      · have Hmn : sint.nat av + sint.nat bs < sint.nat n := by word
        wp_apply wp_symMergeCmpFunc R D data av (av + bs) n cmp xs3 $$ [Hxs]
          with %xs4 ⟨Hxs, %Hp4, %Hs4, %Ho4, %Hst4⟩
        · iframe Hxs; iframe #; ipureintro
          refine ⟨perm_forall Hp3 HD, by word, ?_, ?_⟩
          · have := Htodo _ Hda (Nat.le_refl _) (by omega)
            rwa [Nat.min_eq_left (by omega), ← ebs] at this
          · have := Htodo _ Hdm (by omega) (by omega)
            rwa [Nat.min_eq_right (by omega), ← ebs] at this
        isplitr
        · ipureintro; first | rfl | trivial
        iexists xs4
        iframe
        ipureintro
        exact ⟨Hp4, Hs4, Ho4, Hst4⟩
      · have Hmn : sint.nat n ≤ sint.nat av + sint.nat bs := by word
        isplitr
        · ipureintro; first | rfl | trivial
        iexists xs3
        iframe
        ipureintro
        refine ⟨List.Perm.refl _, ?_, outsideSame_refl _ _ _, stableSame_refl R _⟩
        by_cases h : sint.nat av < sint.nat n
        · have := Htodo _ Hda (Nat.le_refl _) h
          rwa [Nat.min_eq_right (by omega)] at this
        · exact isSortedSeg_short R (by omega)
    iintro %v ⟨%Hv, %xs4, Hpost⟩
    subst Hv
    iNamed Hpost
    wp_auto
    wp_for_post
    iframe
    iexists (bs * W64 2), av, bv, xs4
    iframe
    ipureintro
    have ebs2 : sint.nat (bs * W64 2) = 2 * sint.nat bs := by word
    refine ⟨by word, by omega, fun st hd h => ?_, Hp3.trans Hp4, Hst3.trans Hst4⟩
    rw [ebs2] at hd ⊢
    rcases dvd_lt_add Hdvd hd (by word) with h' | h'
    · subst h'
      rw [Nat.min_eq_right (by word)]
      exact Hs4
    · rw [Nat.min_eq_left (by word)]
      exact isSortedSeg_outside R Ho4 (Or.inl h') (Hdone st hd (by omega))
  · iapply HΦ
    iframe Hxs
    ipureintro
    refine ⟨Hp, ?_, Hst⟩
    by_cases h : 0 < sint.nat n
    · have := Hblk 0 (Nat.dvd_zero _) h
      rwa [Nat.min_eq_right (by word)] at this
    · exact isSortedSeg_short R (by omega)

end proof

end Perennial
