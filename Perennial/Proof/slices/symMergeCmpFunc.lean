/-
The proof of `slices.symMergeCmpFunc`.
-/
module

public import Perennial.Spec.slices.symMergeCmpFunc
public import Perennial.Spec.slices.rotateCmpFunc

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

theorem slices.symMergeCmpFunc.wp_proof
    (wp_rotateCmpFunc : slices.rotateCmpFunc.spec (GF := GF) (hG := hG)) :
    slices.symMergeCmpFunc.spec (GF := GF) (hG := hG) := by
  intro E _ _ Et _ R _ D data a m b cmp xs
  iloeb as IH generalizing %data %a %m %b %xs
  irevert IH
  iapply pdqHide_intro
  iintro #IH
  wp_start as H
  iNamed H
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hxs
  ipersist a
  ipersist m
  ipersist b
  ipersist cmp
  ipersist data
  wp_if_destruct
  · -- `data[a:m]` has one element: insert it into `data[m:b]`
    have Hma : sint.nat m = sint.nat a + 1 := by word
    ihave HI : (∃ (iv jv : w64),
        "i" ∷ i_ptr ↦ iv ∗
        "j" ∷ j_ptr ↦ jv ∗
        "Hxs" ∷ data ↦* xs ∗
        "%Hij" ∷ ⌜sint.Z m ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z jv ∧ sint.Z jv ≤ sint.Z b⌝ ∗
        "%H1" ∷ ⌜sint.nat a + 1 < sint.nat iv → ∀ x y, xs[sint.nat a]? = some x →
          xs[sint.nat iv - 1]? = some y → R y x⌝ ∗
        "%H2" ∷ ⌜sint.nat jv < sint.nat b → ∀ x y, xs[sint.nat a]? = some x →
          xs[sint.nat jv]? = some y → ¬ R y x⌝ : IProp GF) $$ [i j Hxs]
    · iexists m, b
      iframe
      ipureintro
      exact ⟨by word, fun h => absurd h (by word), fun h => absurd h (by word)⟩
    wp_for HI
    wp_if_destruct
    · have Hmid := sint_mid iv jv (by word) (by word) (by word)
      generalize (iv + jv) >>> W64 1 = h at Hmid ⊢
      have Hh : sint.Z iv ≤ sint.Z h ∧ sint.Z h < sint.Z jv := by omega
      list_elem xs (sint.nat h) as xh
      list_elem xs (sint.nat a) as xa
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z h) xs _ xh (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hxh_lookup
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z a) xs _ xa (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hxa_lookup
      wp_apply wp_cmpOn R D cmp (perm_lookup (List.Perm.refl _) HD Hxh_lookup)
        (perm_lookup (List.Perm.refl _) HD Hxa_lookup) $$ Hcmp with %r %Hr
      wp_if_destruct
      · wp_for_post
        iframe
        iexists (h + W64 1), jv
        iframe
        ipureintro
        refine ⟨by word, fun _ x y hx hy => ?_, H2⟩
        rw [show sint.nat (h + W64 1) - 1 = sint.nat h by word, Hxh_lookup] at hy
        rw [Hxa_lookup] at hx
        cases hx; cases hy
        exact Hr.1 (by word)
      · wp_for_post
        iframe
        iexists iv, h
        iframe
        ipureintro
        refine ⟨by word, H1, fun _ x y hx hy => ?_⟩
        rw [Hxh_lookup] at hy
        rw [Hxa_lookup] at hx
        cases hx; cases hy
        exact fun hR => Hif (by have := Hr.2 hR; word)
    have Hji : jv = iv := by word
    subst Hji
    ihave HK : (∃ (kv : w64) (xs1 : List E),
        "k" ∷ k_ptr ↦ kv ∗
        "Hxs" ∷ data ↦* xs1 ∗
        "%Hk" ∷ ⌜sint.Z a ≤ sint.Z kv ∧ sint.Z kv + 1 ≤ sint.Z jv⌝ ∗
        "%Hre" ∷ ⌜Reindexed (rotIdx (sint.nat a) (sint.nat a + 1) (sint.nat kv + 1)) xs xs1⌝ :
        IProp GF) $$ [k Hxs]
    · iexists a, xs
      iframe
      ipureintro
      exact ⟨by word, reindexed_id xs (fun t => by
        unfold rotIdx; (repeat' split) <;> omega)⟩
    wp_for HK
    have Hl := Hre.1
    wp_if_destruct
    · have ek : sint.nat (kv + W64 1) = sint.nat kv + 1 := by word
      list_elem xs1 (sint.nat kv) as x0
      list_elem xs1 (sint.nat (kv + W64 1)) as x1
      slice_index_if
      wp_auto
      slice_index_if
      wp_auto
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z (kv + W64 1)) xs1 _ x1 (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hx1_lookup
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z kv) xs1 _ x0 (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hx0_lookup
      wp_pures
      wp_apply wp_store_slice_index data (sint.Z kv) xs1 x1 $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; constructor <;> word
      wp_pures
      wp_apply wp_store_slice_index data (sint.Z (kv + W64 1)) _ x0 $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; simp only [List.length_set]; constructor <;> word
      wp_for_post
      iframe
      iexists (kv + W64 1), _
      iframe
      ipureintro
      refine ⟨by word, Hre.trans (reindexed_set2 xs1 _ _ x0 x1 Hx0_lookup Hx1_lookup) ?_⟩
      intro t
      have ha : sint.nat a ≤ sint.nat kv := by word
      simp only [sint_toNat]
      rw [ek]
      unfold swapIdx rotIdx
      (repeat' split) <;> omega
    · have ek : sint.nat kv + 1 = sint.nat jv := by word
      rw [ek] at Hre
      rw [Hma] at Hright
      obtain ⟨hs, hp, hst, ho⟩ := symMerge_first R (b := sint.nat b)
        ⟨by word, by word, by word⟩ Hright H1 H2 Hre
      iapply HΦ
      iframe Hxs
      ipureintro
      exact ⟨hp, hs, ho, hst⟩
  have Hma : sint.Z a + 2 ≤ sint.Z m := by word
  clear Hif
  wp_if_destruct
  · -- `data[m:b]` has one element: insert it into `data[a:m]`
    have Hbm : sint.nat b = sint.nat m + 1 := by word
    ihave HI : (∃ (iv jv : w64),
        "i" ∷ i_ptr ↦ iv ∗
        "j" ∷ j_ptr ↦ jv ∗
        "Hxs" ∷ data ↦* xs ∗
        "%Hij" ∷ ⌜sint.Z a ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z jv ∧ sint.Z jv ≤ sint.Z m⌝ ∗
        "%H1" ∷ ⌜sint.nat a < sint.nat iv → ∀ x y, xs[sint.nat iv - 1]? = some x →
          xs[sint.nat m]? = some y → ¬ R y x⌝ ∗
        "%H2" ∷ ⌜sint.nat jv < sint.nat m → ∀ x y, xs[sint.nat jv]? = some x →
          xs[sint.nat m]? = some y → R y x⌝ : IProp GF) $$ [i j Hxs]
    · iexists a, m
      iframe
      ipureintro
      exact ⟨by word, fun h => absurd h (by word), fun h => absurd h (by word)⟩
    wp_for HI
    wp_if_destruct
    · have Hmid := sint_mid iv jv (by word) (by word) (by word)
      generalize (iv + jv) >>> W64 1 = h at Hmid ⊢
      have Hh : sint.Z iv ≤ sint.Z h ∧ sint.Z h < sint.Z jv := by omega
      list_elem xs (sint.nat m) as xm
      list_elem xs (sint.nat h) as xh
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z m) xs _ xm (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hxm_lookup
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z h) xs _ xh (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hxh_lookup
      wp_apply wp_cmpOn R D cmp (perm_lookup (List.Perm.refl _) HD Hxm_lookup)
        (perm_lookup (List.Perm.refl _) HD Hxh_lookup) $$ Hcmp with %r %Hr
      wp_if_destruct
      · wp_for_post
        iframe
        iexists iv, h
        iframe
        ipureintro
        refine ⟨by word, H1, fun _ x y hx hy => ?_⟩
        rw [Hxh_lookup] at hx
        rw [Hxm_lookup] at hy
        cases hx; cases hy
        exact Hr.1 (by word)
      · wp_for_post
        iframe
        iexists (h + W64 1), jv
        iframe
        ipureintro
        refine ⟨by word, fun _ x y hx hy => ?_, H2⟩
        rw [show sint.nat (h + W64 1) - 1 = sint.nat h by word, Hxh_lookup] at hx
        rw [Hxm_lookup] at hy
        cases hx; cases hy
        exact fun hR => Hif (by have := Hr.2 hR; word)
    have Hji : jv = iv := by word
    subst Hji
    ihave HK : (∃ (kv : w64) (xs1 : List E),
        "k" ∷ k_ptr ↦ kv ∗
        "Hxs" ∷ data ↦* xs1 ∗
        "%Hk" ∷ ⌜sint.Z jv ≤ sint.Z kv ∧ sint.Z kv ≤ sint.Z m⌝ ∗
        "%Hre" ∷ ⌜Reindexed (rotIdx (sint.nat kv) (sint.nat m) (sint.nat m + 1)) xs xs1⌝ :
        IProp GF) $$ [k Hxs]
    · iexists m, xs
      iframe
      ipureintro
      exact ⟨by word, reindexed_id xs (fun t => by
        unfold rotIdx; (repeat' split) <;> omega)⟩
    wp_for HK
    have Hl := Hre.1
    wp_if_destruct
    · have ek : sint.nat (kv - W64 1) = sint.nat kv - 1 := by word
      list_elem xs1 (sint.nat kv) as x0
      list_elem xs1 (sint.nat (kv - W64 1)) as x1
      slice_index_if
      wp_auto
      slice_index_if
      wp_auto
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z (kv - W64 1)) xs1 _ x1 (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hx1_lookup
      slice_index_if
      wp_apply wp_load_slice_index data (sint.Z kv) xs1 _ x0 (by word) $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; exact Hx0_lookup
      wp_pures
      wp_apply wp_store_slice_index data (sint.Z kv) xs1 x1 $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; constructor <;> word
      wp_pures
      wp_apply wp_store_slice_index data (sint.Z (kv - W64 1)) _ x0 $$ [Hxs] with Hxs
      · iframe Hxs; ipureintro; simp only [List.length_set]; constructor <;> word
      wp_for_post
      iframe
      iexists (kv - W64 1), _
      iframe
      ipureintro
      refine ⟨by word, Hre.trans (reindexed_set2 xs1 _ _ x0 x1 Hx0_lookup Hx1_lookup) ?_⟩
      intro t
      have hk0 : 0 < sint.nat kv := by word
      have hkm : sint.nat kv ≤ sint.nat m := by word
      simp only [sint_toNat]
      rw [ek]
      unfold swapIdx rotIdx
      (repeat' split) <;> omega
    · have ek : kv = jv := by word
      subst ek
      obtain ⟨hs, hp, hst, ho⟩ := symMerge_last R (a := sint.nat a)
        ⟨by word, by word, by word⟩ Hleft H1 H2 Hre
      rw [← Hbm] at hs ho
      iapply HΦ
      iframe Hxs
      ipureintro
      exact ⟨hp, hs, ho, hst⟩
  have Hbm : sint.Z m + 2 ≤ sint.Z b := by word
  clear Hif
  have Hmid := sint_mid a b (by word) (by word) (by word)
  generalize (a + b) >>> W64 1 = mid at Hmid ⊢
  have Hn : sint.Z (mid + m) = sint.Z mid + sint.Z m := by word
  ipersist mid
  ipersist n
  -- the range `[s0, r0]` of the binary search
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (s0 r0 : w64),
      "start" ∷ start_ptr ↦ s0 ∗
      "r" ∷ r_ptr ↦ r0 ∗
      "%Hs0" ∷ ⌜sint.Z a ≤ sint.Z s0 ∧ sint.Z s0 ≤ sint.Z r0⌝ ∗
      "%Hr0" ∷ ⌜sint.Z r0 ≤ sint.Z m ∧ sint.Z r0 ≤ sint.Z mid⌝ ∗
      "%He0" ∷ ⌜sint.Z mid + sint.Z m - sint.Z s0 ≤ sint.Z b⌝ ∗
      "%Hs1" ∷ ⌜sint.Z s0 = sint.Z a ∨ sint.Z mid + sint.Z m - sint.Z s0 = sint.Z b⌝ ∗
      "%Hr1" ∷ ⌜sint.Z r0 = sint.Z m ∨ sint.Z r0 = sint.Z mid⌝))) $$ [start r]
  · wp_if_destruct
    · isplitr
      · ipureintro; first | rfl | trivial
      iexists _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ⟨by word, by word⟩, by word, Or.inr (by word), Or.inr rfl⟩
    · isplitr
      · ipureintro; first | rfl | trivial
      iexists _, _
      iframe
      ipureintro
      refine ⟨⟨by word, by word⟩, ⟨by word, by word⟩, by word, Or.inl rfl, Or.inl rfl⟩
  iintro %v ⟨%Hv, %s0, %r0, Hpost⟩
  subst Hv
  iNamed Hpost
  wp_auto
  ihave HI : (∃ (sv rv : w64),
      "start" ∷ start_ptr ↦ sv ∗
      "r" ∷ r_ptr ↦ rv ∗
      "Hxs" ∷ data ↦* xs ∗
      "%Hsr" ∷ ⌜sint.Z s0 ≤ sint.Z sv ∧ sint.Z sv ≤ sint.Z rv ∧ sint.Z rv ≤ sint.Z r0⌝ ∗
      "%H1" ∷ ⌜sint.Z s0 < sint.Z sv → ∀ x y, xs[sint.nat sv - 1]? = some x →
        xs[sint.nat mid + sint.nat m - sint.nat sv]? = some y → ¬ R y x⌝ ∗
      "%H2" ∷ ⌜sint.Z rv < sint.Z r0 → ∀ x y, xs[sint.nat rv]? = some x →
        xs[sint.nat mid + sint.nat m - sint.nat rv - 1]? = some y → R y x⌝ : IProp GF)
      $$ [start r Hxs]
  · iexists s0, r0
    iframe
    ipureintro
    exact ⟨by word, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  wp_for HI
  wp_if_destruct
  · have Hc := sint_mid sv rv (by word) (by word) (by word)
    generalize (sv + rv) >>> W64 1 = c at Hc ⊢
    have Hc' : sint.Z sv ≤ sint.Z c ∧ sint.Z c < sint.Z rv := by omega
    have Hpc : sint.nat (mid + m - W64 1 - c) = sint.nat mid + sint.nat m - sint.nat c - 1 := by
      word
    list_elem xs (sint.nat (mid + m - W64 1 - c)) as xp
    list_elem xs (sint.nat c) as xc
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z (mid + m - W64 1 - c)) xs _ xp (by word) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxp_lookup
    slice_index_if
    wp_apply wp_load_slice_index data (sint.Z c) xs _ xc (by word) $$ [Hxs] with Hxs
    · iframe Hxs; ipureintro; exact Hxc_lookup
    wp_apply wp_cmpOn R D cmp (perm_lookup (List.Perm.refl _) HD Hxp_lookup)
      (perm_lookup (List.Perm.refl _) HD Hxc_lookup) $$ Hcmp with %r %Hr
    rw [Hpc] at Hxp_lookup
    wp_if_destruct
    · wp_for_post
      iframe
      iexists sv, c
      iframe
      ipureintro
      refine ⟨by word, H1, fun _ x y hx hy => ?_⟩
      rw [Hxc_lookup] at hx
      rw [Hxp_lookup] at hy
      cases hx; cases hy
      exact Hr.1 (by word)
    · wp_for_post
      iframe
      iexists (c + W64 1), rv
      iframe
      ipureintro
      refine ⟨by word, fun _ x y hx hy => ?_, H2⟩
      have ec : sint.nat (c + W64 1) = sint.nat c + 1 := by word
      rw [ec, show sint.nat c + 1 - 1 = sint.nat c by omega, Hxc_lookup] at hx
      rw [ec, show sint.nat mid + sint.nat m - (sint.nat c + 1) =
        sint.nat mid + sint.nat m - sint.nat c - 1 by omega, Hxp_lookup] at hy
      cases hx; cases hy
      exact fun hR => Hif (by have := Hr.2 hR; word)
  have Hrs : rv = sv := by word
  subst Hrs
  clear Hif
  have He : sint.Z (mid + m - rv) = sint.Z mid + sint.Z m - sint.Z rv := by word
  generalize mid + m - rv = e at He ⊢
  ipersist start
  irename «end» => Hend
  ipersist Hend
  have hb : sint.nat a ≤ sint.nat rv ∧ sint.nat rv ≤ sint.nat m ∧ sint.nat m ≤ sint.nat e ∧
      sint.nat e ≤ sint.nat b ∧ sint.nat b ≤ xs.length := by word
  have hmid : sint.nat rv + (sint.nat e - sint.nat m) = sint.nat mid := by word
  have hen : sint.nat e = sint.nat mid + sint.nat m - sint.nat rv := by word
  -- rotate
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (xs1 : List E),
      "Hxs" ∷ data ↦* xs1 ∗
      "%Hrot" ∷ ⌜Reindexed (rotIdx (sint.nat rv) (sint.nat m) (sint.nat e)) xs xs1⌝))) $$ [Hxs]
  · wp_if_destruct
    · wp_if_destruct
      · wp_apply wp_rotateCmpFunc data rv m e cmp xs $$ [Hxs] with %xs1 ⟨Hxs, %Hrot⟩
        · iframe Hxs; iframe #; ipureintro; word
        isplitr
        · ipureintro; first | rfl | trivial
        iexists xs1
        iframe
        ipureintro
        exact Hrot
      · isplitr
        · ipureintro; first | rfl | trivial
        iexists xs
        iframe
        ipureintro
        have h : sint.nat m = sint.nat e := by word
        exact reindexed_id xs (fun t => by unfold rotIdx; (repeat' split) <;> omega)
    · isplitr
      · ipureintro; first | rfl | trivial
      iexists xs
      iframe
      ipureintro
      have h : sint.nat rv = sint.nat m := by word
      exact reindexed_id xs (fun t => by unfold rotIdx; (repeat' split) <;> omega)
  iintro %v ⟨%Hv, %xs1, Hpost⟩
  subst Hv
  iNamed Hpost
  obtain ⟨S1, S2, S3, S4, SL, Hp1, Hst1, Ho1⟩ := symMerge_rot R hb Hleft Hright
    (fun h1 h2 x y hx hy => H1 (by
      rcases Hs1 with h | h <;> word) x y hx (by rw [← hen]; exact hy))
    (fun h1 h2 x y hx hy => H2 (by
      rcases Hr1 with h | h <;> word) x y hx (by rw [← hen]; exact hy)) Hrot
  rw [hmid] at S2 S3 SL
  have Hl1 := Hp1.length_eq
  clear H1 H2 Hrot Hleft Hright
  wp_auto
  irevert IH
  iapply pdqHide_elim
  iintro #IH
  -- merge the left half
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (xs2 : List E),
      "Hxs" ∷ data ↦* xs2 ∗
      "%Hp2" ∷ ⌜xs1 ≡ₚ xs2⌝ ∗
      "%HL" ∷ ⌜IsSortedSeg R xs2 (sint.nat a) (sint.nat mid)⌝ ∗
      "%Ho2" ∷ ⌜OutsideSame xs1 xs2 (sint.nat a) (sint.nat mid)⌝ ∗
      "%Hst2" ∷ ⌜StableSame R xs1 xs2⌝))) $$ [Hxs]
  · have skip : ¬ (sint.Z a < sint.Z rv ∧ sint.Z rv < sint.Z mid) →
        IsSortedSeg R xs1 (sint.nat a) (sint.nat mid) := by
      intro h
      by_cases h' : sint.Z rv = sint.Z a
      · rw [show sint.nat a = sint.nat rv by word]; exact S2
      · rw [show sint.nat mid = sint.nat rv by word]; exact S1
    wp_if_destruct
    · wp_if_destruct
      · rw [func_unfold]
        wp_apply IH $$ %data %a %rv %mid %xs1 [Hxs]
          with %xs2 ⟨Hxs, %Hp2, %HL, %Ho2, %Hst2⟩
        · iframe Hxs; iframe #; ipureintro
          exact ⟨perm_forall Hp1 HD, by word, S1, S2⟩
        isplitr
        · ipureintro; first | rfl | trivial
        iexists xs2
        iframe
        ipureintro
        exact ⟨Hp2, HL, Ho2, Hst2⟩
      · isplitr
        · ipureintro; first | rfl | trivial
        iexists xs1
        iframe
        ipureintro
        exact ⟨List.Perm.refl _, skip (fun h => Hif h.2), outsideSame_refl _ _ _,
          stableSame_refl R _⟩
    · isplitr
      · ipureintro; first | rfl | trivial
      iexists xs1
      iframe
      ipureintro
      exact ⟨List.Perm.refl _, skip (fun h => Hif h.1), outsideSame_refl _ _ _,
        stableSame_refl R _⟩
  iintro %v ⟨%Hv, %xs2, Hpost⟩
  subst Hv
  iNamed Hpost
  have hmb : sint.nat a ≤ sint.nat mid ∧ sint.nat mid ≤ sint.nat b ∧
      sint.nat b ≤ xs1.length := by word
  have S3' := isSortedSeg_outside R Ho2 (Or.inr (Nat.le_refl _)) S3
  have S4' := isSortedSeg_outside R Ho2 (Or.inr (by word)) S4
  have SL' := segLe_perm R SL Hp2 Ho2 (Or.inl ⟨rfl, rfl⟩) hmb
  have Hl2 := Hp2.length_eq
  wp_auto
  -- merge the right half
  wp_bind (if: _ then _ else _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗ ∃ (xs3 : List E),
      "Hxs" ∷ data ↦* xs3 ∗
      "%Hp3" ∷ ⌜xs2 ≡ₚ xs3⌝ ∗
      "%HRt" ∷ ⌜IsSortedSeg R xs3 (sint.nat mid) (sint.nat b)⌝ ∗
      "%Ho3" ∷ ⌜OutsideSame xs2 xs3 (sint.nat mid) (sint.nat b)⌝ ∗
      "%Hst3" ∷ ⌜StableSame R xs2 xs3⌝))) $$ [Hxs]
  · have skip : ¬ (sint.Z mid < sint.Z e ∧ sint.Z e < sint.Z b) →
        IsSortedSeg R xs2 (sint.nat mid) (sint.nat b) := by
      intro h
      by_cases h' : sint.Z e = sint.Z b
      · rw [show sint.nat b = sint.nat e by word]; exact S3'
      · rw [show sint.nat mid = sint.nat e by word]; exact S4'
    wp_if_destruct
    · wp_if_destruct
      · rw [func_unfold]
        wp_apply IH $$ %data %mid %e %b %xs2 [Hxs]
          with %xs3 ⟨Hxs, %Hp3, %HRt, %Ho3, %Hst3⟩
        · iframe Hxs; iframe #; ipureintro
          exact ⟨perm_forall (Hp1.trans Hp2) HD, by word, S3', S4'⟩
        isplitr
        · ipureintro; first | rfl | trivial
        iexists xs3
        iframe
        ipureintro
        exact ⟨Hp3, HRt, Ho3, Hst3⟩
      · isplitr
        · ipureintro; first | rfl | trivial
        iexists xs2
        iframe
        ipureintro
        exact ⟨List.Perm.refl _, skip (fun h => Hif h.2), outsideSame_refl _ _ _,
          stableSame_refl R _⟩
    · isplitr
      · ipureintro; first | rfl | trivial
      iexists xs2
      iframe
      ipureintro
      exact ⟨List.Perm.refl _, skip (fun h => Hif h.1), outsideSame_refl _ _ _,
        stableSame_refl R _⟩
  iintro %v ⟨%Hv, %xs3, Hpost⟩
  subst Hv
  iNamed Hpost
  wp_auto
  iapply HΦ
  iframe Hxs
  ipureintro
  refine ⟨(Hp1.trans Hp2).trans Hp3, ?_, ?_, (Hst1.trans Hst2).trans Hst3⟩
  · exact isSortedSeg_join R (isSortedSeg_outside R Ho3 (Or.inl (Nat.le_refl _)) HL) HRt
      (segLe_perm R SL' Hp3 Ho3 (Or.inr ⟨rfl, rfl⟩) (by rw [← Hl2]; exact hmb))
  · exact outsideSame_trans _ _ _ _ _ Ho1 (outsideSame_trans _ _ _ _ _
      (outsideSame_loosen _ _ _ _ _ _ Ho2 (Nat.le_refl _) hmb.2.1)
      (outsideSame_loosen _ _ _ _ _ _ Ho3 hmb.1 (Nat.le_refl _)))

end proof

end Perennial
