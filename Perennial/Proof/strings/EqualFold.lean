/-
The proof of `strings.EqualFold`.
-/
module

public import Perennial.Spec.strings.EqualFold
public import Perennial.Spec.unicode.utf8.DecodeRuneInString
public import Perennial.Spec.unicode.SimpleFold

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

theorem strings.EqualFold.wp_proof
    (wp_DecodeRuneInString : unicode.utf8.DecodeRuneInString.spec (GF := GF) (hG := hG))
    (wp_SimpleFold : unicode.SimpleFold.spec (GF := GF) (hG := hG)) :
    strings.EqualFold.spec (GF := GF) (hG := hG) := fun s t => by
  wp_start as #Hpkg
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hls
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %Hlt
  wp_func_call
  wp_auto
  -- `n = min(len(s), len(t))`
  obtain ⟨n, hn, hn1, hn2⟩ : ∃ n : w64, (if decide (sint.Z (W64 s.length) < sint.Z (W64 t.length))
      then W64 s.length else W64 t.length) = n ∧ sint.Z n = min s.length t.length ∧ 0 ≤ sint.Z n := by
    refine ⟨_, rfl, ?_⟩
    split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> constructor <;> word
  have hif : ∀ Ψ : val → IProp GF, Ψ #n ⊢
      WP (If (Val #(decide (sint.Z (W64 s.length) < sint.Z (W64 t.length))))
        (Val #(W64 s.length)) (Val #(W64 t.length))) {{ Ψ }} := by
    intro Ψ
    iintro H
    by_cases hc : sint.Z (W64 s.length) < sint.Z (W64 t.length)
    · rw [ite_eq_left (by simpa using hc)] at hn
      subst hn
      simp only [hc, decide_true]
      wp_pures; iexact H
    · rw [ite_eq_right (by simpa using hc)] at hn
      subst hn
      simp only [hc, decide_false]
      wp_pures; iexact H
  wp_bind (If _ _ _)
  iapply hif
  wp_auto
  clear hif hn
  ihave HI : (∃ (i : w64),
      "i" ∷ i_ptr ↦ i ∗
      "%Hi" ∷ ⌜0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z n ∧ strings.asciiFoldPrefix s t (sint.nat i)⌝ :
      IProp GF) $$ [i]
  · iexists _
    iframe
    ipureintro
    exact ⟨by word, by word, strings.asciiFoldPrefix_zero s t⟩
  wp_for HI
  obtain ⟨hi0, hin, hpre⟩ := Hi
  wp_if_destruct
  · -- an iteration: the bytes at `i`
    have hlt : sint.Z i < sint.Z n := by
      exact Hif
    have hmin1 := Nat.min_le_left s.length t.length
    have hmin2 := Nat.min_le_right s.length t.length
    have his : sint.nat i < s.length := by word
    have hit : sint.nat i < t.length := by word
    obtain ⟨a, ha⟩ : ∃ a, s[sint.nat i]? = some a := ⟨_, List.getElem?_eq_getElem his⟩
    obtain ⟨b, hb⟩ : ∃ b, t[sint.nat i]? = some b := ⟨_, List.getElem?_eq_getElem hit⟩
    simp only [ite_eq_left hi0, ha]
    wp_auto
    simp only [ite_eq_left hi0, hb]
    wp_auto
    wp_if_destruct
    · -- a non-ASCII byte: the general case
      wp_for_post
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
      rw [ite_eq_left (by word)]
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
      rw [ite_eq_left (by word)]
      wp_auto
      have hs' : List.take (sint.nat (W64 s.length) - sint.nat i) (List.drop (sint.nat i) s) =
          s.drop (sint.nat i) := List.take_of_length_le (by simp; word)
      have ht' : List.take (sint.nat (W64 t.length) - sint.nat i) (List.drop (sint.nat i) t) =
          t.drop (sint.nat i) := List.take_of_length_le (by simp; word)
      rw [hs', ht']
      have heq := strings.equalFold_ascii_prefix s t _ hpre
      generalize s.drop (sint.nat i) = s' at heq ⊢
      generalize t.drop (sint.nat i) = t' at heq ⊢
      wp_apply (wp_string_for_range s' _ (fun j => iprop(
          «$res0_ptr» ↦ zero_val Bool ∗ (∃ v : w32, sr_ptr ↦ v) ∗
          (∀ b, ⌜b = true ↔ strings.equalFold s t⌝ -∗ Φ #b) ∗
          (∃ (tc : GoString) (pre : List w32), t_ptr ↦ tc ∗
            ⌜strings.runeValues t' = pre ++ strings.runeValues tc ∧ pre.length = j ∧
              List.Forall₂ unicode.foldEquiv ((strings.runeValues s').take j) pre⌝))))
        $$ [«$res0» sr HΦ t]
      · iframe
        iexists []
        ipureintro
        exact ⟨rfl, rfl, by simp⟩
      · imodintro
        iintro %j %k %r %hk ⟨Hres, ⟨%v, Hsr⟩, HΦ, ⟨%tc, %pre, Ht, %Hinv⟩⟩
        obtain ⟨Hrt, Hpl, Hf2⟩ := Hinv
        have hrs := strings.runeValues_getElem? s' j k r hk
        have hjl : j < (strings.runeValues s').length := (List.getElem?_eq_some_iff.1 hrs).1
        wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
        wp_if_destruct
        · -- `t` is exhausted
          iapply forRangePostcondition_return
          wp_auto
          iapply HΦ
          ipureintro
          have htc : tc = [] := List.eq_nil_of_length_eq_zero (by word)
          subst htc
          simp only [Bool.false_eq_true, false_iff]
          rw [heq]; unfold strings.equalFold
          rw [Hrt, strings.runeValues_nil, List.append_nil]
          exact strings.not_forall₂_short _ _ _ j Hpl hjl
        have htc : tc ≠ [] := fun h => by subst h; simp at Hif
        wp_apply wp_DecodeRuneInString as %tr %size %Hd
        obtain ⟨Hw, -, Hdr⟩ := Hd
        obtain ⟨htr, hsize⟩ := Hdr htc
        try wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
        have hw2 : 1 ≤ sint.Z size ∧ sint.Z size ≤ tc.length := by
          rcases Hw with ⟨h1, _⟩ | ⟨_, h2, h3⟩
          · exact absurd h1 htc
          · exact ⟨h2, h3⟩
        rw [ite_eq_left (by word)]
        wp_auto
        have htc' : List.take (sint.nat (W64 tc.length) - sint.nat size) (List.drop (sint.nat size) tc) =
            tc.drop (sint.nat size) := List.take_of_length_le (by simp; word)
        rw [htc']
        have hcons : strings.runeValues tc = tr :: strings.runeValues (tc.drop (sint.nat size)) := by
          rw [strings.runeValues_cons tc htc, ← htr, ← hsize]
        have hr0 : 0 ≤ sint.Z r :=
          strings.runeValues_nonneg s' r (List.mem_of_getElem? hrs)
        have htr0 : 0 ≤ sint.Z tr := strings.runeValues_nonneg tc tr (by rw [hcons]; simp)
        wp_if_destruct
        · -- equal runes
          iapply forRangePostcondition_continue
          iframe
          iexists (pre ++ [tr])
          iframe
          ipureintro
          refine ⟨by rw [Hrt, hcons, List.append_assoc]; rfl, by simp [Hpl],
            strings.forall₂_take_succ _ _ _ _ _ _ Hf2 hrs ?_⟩
          rw [Hif]; exact unicode.foldEquiv_refl _
        have hne : sint.Z r ≠ sint.Z tr := fun h => Hif (by word)
        rcases Int.lt_or_gt_of_ne hne with hlt' | hlt'
        · wp_if_destruct
          · exfalso; word
          have hlo0 := hr0
          have hfold : unicode.foldEquiv r tr ↔ unicode.foldEquiv r tr := Iff.rfl

          -- `r < tr`: the ASCII case rule, or a search of `r`'s orbit for `tr`
          wp_if_destruct
          · -- `tr` is ASCII
            repeat' (first | wp_if_destruct | wp_auto)
            all_goals first
              | (iapply forRangePostcondition_continue
                 iframe
                 iexists (pre ++ [_])
                 iframe
                 ipureintro
                 refine ⟨by rw [Hrt, hcons, List.append_assoc]; rfl, by simp [Hpl],
                   strings.forall₂_take_succ _ _ _ _ _ _ Hf2 hrs (hfold.2
                     ((strings.rune_ascii_fold_iff _ _ hlo0 hlt' (by word)).1
                       ⟨by word, by word, by rfl⟩))⟩)
              | (iapply forRangePostcondition_return
                 wp_auto
                 iapply HΦ
                 ipureintro
                 simp only [Bool.false_eq_true, false_iff]
                 rw [heq]; unfold strings.equalFold; rw [Hrt, hcons]
                 refine strings.not_forall₂_at _ _ _ _ j _ _ Hpl hrs (fun hf => ?_)
                 have := (strings.rune_ascii_fold_iff _ _ hlo0 hlt' (by word)).2 (hfold.1 hf)
                 word)
          · -- the search of `r`'s orbit
            wp_apply wp_SimpleFold
            ihave HJ : (∃ (kk : Nat),
                "r" ∷ r_ptr ↦ unicode.foldIter kk r ∗
                "%Hk" ∷ ⌜1 ≤ kk ∧ ∀ j', 1 ≤ j' → j' < kk →
                  unicode.foldIter j' r ≠ r ∧ sint.Z (unicode.foldIter j' r) < sint.Z tr⌝ :
                IProp GF) $$ [r]
            · iexists 1
              rw [strings.foldIter_one]
              iframe
              ipureintro
              exact ⟨Nat.le_refl _, fun j' h1 h2 => absurd h2 (by omega)⟩
            wp_for HJ
            obtain ⟨hk1, hkpre⟩ := Hk
            have hsearch := unicode.foldIter_search r tr hlt' kk hk1 hkpre
            by_cases hc1 : unicode.foldIter kk r = r
            · -- `r == r`: the search ends
              have hexit : unicode.foldIter kk r = r ∨ sint.Z tr ≤ sint.Z (unicode.foldIter kk r) :=
                Or.inl hc1
              rw [decide_eq_true hc1]
              try wp_auto
              repeat (first
                | rw [ite_eq_left (decide_eq_true rfl)]
                | rw [ite_eq_left (decide_eq_true trivial)]
                | rw [ite_eq_right (fun h => Bool.false_ne_true (go.intoVal_inj (of_decide_eq_true h)))]
                | wp_auto)
              try wp_auto
              by_cases hc3 : unicode.foldIter kk r = tr
              · rw [decide_eq_true hc3]
                wp_auto
                iapply forRangePostcondition_continue
                iframe
                iexists (pre ++ [tr])
                iframe
                ipureintro
                refine ⟨by rw [Hrt, hcons, List.append_assoc]; rfl, by simp [Hpl],
                  strings.forall₂_take_succ _ _ _ _ _ _ Hf2 hrs (hfold.2 ((hsearch hexit).1 hc3))⟩
              · rw [decide_eq_false hc3]
                wp_auto
                iapply forRangePostcondition_return
                wp_auto
                iapply HΦ
                ipureintro
                simp only [Bool.false_eq_true, false_iff]
                rw [heq]; unfold strings.equalFold; rw [Hrt, hcons]
                exact strings.not_forall₂_at _ _ _ _ j r tr Hpl hrs
                  (fun hf => hc3 ((hsearch hexit).2 (hfold.1 hf)))
            · rw [decide_eq_false hc1]
              try wp_auto
              by_cases hc2 : sint.Z (unicode.foldIter kk r) < sint.Z tr
              · -- the next rune of the orbit
                rw [decide_eq_true hc2]
                try wp_auto
                repeat (first
                  | rw [ite_eq_left (decide_eq_true rfl)]
                  | rw [ite_eq_left (decide_eq_true trivial)]
                  | rw [ite_eq_right (fun h => Bool.false_ne_true (go.intoVal_inj (of_decide_eq_true h)))]
                  | wp_auto)
                try wp_auto
                wp_apply wp_SimpleFold
                wp_for_post
                iframe
                iexists (kk + 1)
                rw [strings.foldIter_succ']
                iframe
                ipureintro
                refine ⟨by omega, fun j' h1 h2 => ?_⟩
                rcases Nat.lt_or_ge j' kk with h3 | h3
                · exact hkpre j' h1 h3
                · obtain rfl : j' = kk := by omega
                  exact ⟨hc1, hc2⟩
              · -- `r >= tr`: the search ends
                have hexit : unicode.foldIter kk r = r ∨ sint.Z tr ≤ sint.Z (unicode.foldIter kk r) :=
                  Or.inr (by omega)
                rw [decide_eq_false hc2]
                try wp_auto
                repeat (first
                  | rw [ite_eq_left (decide_eq_true rfl)]
                  | rw [ite_eq_left (decide_eq_true trivial)]
                  | rw [ite_eq_right (fun h => Bool.false_ne_true (go.intoVal_inj (of_decide_eq_true h)))]
                  | wp_auto)
                try wp_auto
                by_cases hc3 : unicode.foldIter kk r = tr
                · rw [decide_eq_true hc3]
                  wp_auto
                  iapply forRangePostcondition_continue
                  iframe
                  iexists (pre ++ [tr])
                  iframe
                  ipureintro
                  refine ⟨by rw [Hrt, hcons, List.append_assoc]; rfl, by simp [Hpl],
                    strings.forall₂_take_succ _ _ _ _ _ _ Hf2 hrs (hfold.2 ((hsearch hexit).1 hc3))⟩
                · rw [decide_eq_false hc3]
                  wp_auto
                  iapply forRangePostcondition_return
                  wp_auto
                  iapply HΦ
                  ipureintro
                  simp only [Bool.false_eq_true, false_iff]
                  rw [heq]; unfold strings.equalFold; rw [Hrt, hcons]
                  exact strings.not_forall₂_at _ _ _ _ j r tr Hpl hrs
                    (fun hf => hc3 ((hsearch hexit).2 (hfold.1 hf)))
        · wp_if_destruct
          · have hlo0 := htr0
            have hfold : unicode.foldEquiv r tr ↔ unicode.foldEquiv tr r := strings.foldEquiv_symm_iff r tr

            -- `tr < r`: the ASCII case rule, or a search of `tr`'s orbit for `r`
            wp_if_destruct
            · -- `r` is ASCII
              repeat' (first | wp_if_destruct | wp_auto)
              all_goals first
                | (iapply forRangePostcondition_continue
                   iframe
                   iexists (pre ++ [_])
                   iframe
                   ipureintro
                   refine ⟨by rw [Hrt, hcons, List.append_assoc]; rfl, by simp [Hpl],
                     strings.forall₂_take_succ _ _ _ _ _ _ Hf2 hrs (hfold.2
                       ((strings.rune_ascii_fold_iff _ _ hlo0 hlt' (by word)).1
                         ⟨by word, by word, by rfl⟩))⟩)
                | (iapply forRangePostcondition_return
                   wp_auto
                   iapply HΦ
                   ipureintro
                   simp only [Bool.false_eq_true, false_iff]
                   rw [heq]; unfold strings.equalFold; rw [Hrt, hcons]
                   refine strings.not_forall₂_at _ _ _ _ j _ _ Hpl hrs (fun hf => ?_)
                   have := (strings.rune_ascii_fold_iff _ _ hlo0 hlt' (by word)).2 (hfold.1 hf)
                   word)
            · -- the search of `tr`'s orbit
              wp_apply wp_SimpleFold
              ihave HJ : (∃ (kk : Nat),
                  "r" ∷ r_ptr ↦ unicode.foldIter kk tr ∗
                  "%Hk" ∷ ⌜1 ≤ kk ∧ ∀ j', 1 ≤ j' → j' < kk →
                    unicode.foldIter j' tr ≠ tr ∧ sint.Z (unicode.foldIter j' tr) < sint.Z r⌝ :
                  IProp GF) $$ [r]
              · iexists 1
                rw [strings.foldIter_one]
                iframe
                ipureintro
                exact ⟨Nat.le_refl _, fun j' h1 h2 => absurd h2 (by omega)⟩
              wp_for HJ
              obtain ⟨hk1, hkpre⟩ := Hk
              have hsearch := unicode.foldIter_search tr r hlt' kk hk1 hkpre
              by_cases hc1 : unicode.foldIter kk tr = tr
              · -- `r == tr`: the search ends
                have hexit : unicode.foldIter kk tr = tr ∨ sint.Z r ≤ sint.Z (unicode.foldIter kk tr) :=
                  Or.inl hc1
                rw [decide_eq_true hc1]
                try wp_auto
                repeat (first
                  | rw [ite_eq_left (decide_eq_true rfl)]
                  | rw [ite_eq_left (decide_eq_true trivial)]
                  | rw [ite_eq_right (fun h => Bool.false_ne_true (go.intoVal_inj (of_decide_eq_true h)))]
                  | wp_auto)
                try wp_auto
                by_cases hc3 : unicode.foldIter kk tr = r
                · rw [decide_eq_true hc3]
                  wp_auto
                  iapply forRangePostcondition_continue
                  iframe
                  iexists (pre ++ [tr])
                  iframe
                  ipureintro
                  refine ⟨by rw [Hrt, hcons, List.append_assoc]; rfl, by simp [Hpl],
                    strings.forall₂_take_succ _ _ _ _ _ _ Hf2 hrs (hfold.2 ((hsearch hexit).1 hc3))⟩
                · rw [decide_eq_false hc3]
                  wp_auto
                  iapply forRangePostcondition_return
                  wp_auto
                  iapply HΦ
                  ipureintro
                  simp only [Bool.false_eq_true, false_iff]
                  rw [heq]; unfold strings.equalFold; rw [Hrt, hcons]
                  exact strings.not_forall₂_at _ _ _ _ j r tr Hpl hrs
                    (fun hf => hc3 ((hsearch hexit).2 (hfold.1 hf)))
              · rw [decide_eq_false hc1]
                try wp_auto
                by_cases hc2 : sint.Z (unicode.foldIter kk tr) < sint.Z r
                · -- the next rune of the orbit
                  rw [decide_eq_true hc2]
                  try wp_auto
                  repeat (first
                    | rw [ite_eq_left (decide_eq_true rfl)]
                    | rw [ite_eq_left (decide_eq_true trivial)]
                    | rw [ite_eq_right (fun h => Bool.false_ne_true (go.intoVal_inj (of_decide_eq_true h)))]
                    | wp_auto)
                  try wp_auto
                  wp_apply wp_SimpleFold
                  wp_for_post
                  iframe
                  iexists (kk + 1)
                  rw [strings.foldIter_succ']
                  iframe
                  ipureintro
                  refine ⟨by omega, fun j' h1 h2 => ?_⟩
                  rcases Nat.lt_or_ge j' kk with h3 | h3
                  · exact hkpre j' h1 h3
                  · obtain rfl : j' = kk := by omega
                    exact ⟨hc1, hc2⟩
                · -- `r >= r`: the search ends
                  have hexit : unicode.foldIter kk tr = tr ∨ sint.Z r ≤ sint.Z (unicode.foldIter kk tr) :=
                    Or.inr (by omega)
                  rw [decide_eq_false hc2]
                  try wp_auto
                  repeat (first
                    | rw [ite_eq_left (decide_eq_true rfl)]
                    | rw [ite_eq_left (decide_eq_true trivial)]
                    | rw [ite_eq_right (fun h => Bool.false_ne_true (go.intoVal_inj (of_decide_eq_true h)))]
                    | wp_auto)
                  try wp_auto
                  by_cases hc3 : unicode.foldIter kk tr = r
                  · rw [decide_eq_true hc3]
                    wp_auto
                    iapply forRangePostcondition_continue
                    iframe
                    iexists (pre ++ [tr])
                    iframe
                    ipureintro
                    refine ⟨by rw [Hrt, hcons, List.append_assoc]; rfl, by simp [Hpl],
                      strings.forall₂_take_succ _ _ _ _ _ _ Hf2 hrs (hfold.2 ((hsearch hexit).1 hc3))⟩
                  · rw [decide_eq_false hc3]
                    wp_auto
                    iapply forRangePostcondition_return
                    wp_auto
                    iapply HΦ
                    ipureintro
                    simp only [Bool.false_eq_true, false_iff]
                    rw [heq]; unfold strings.equalFold; rw [Hrt, hcons]
                    exact strings.not_forall₂_at _ _ _ _ j r tr Hpl hrs
                      (fun hf => hc3 ((hsearch hexit).2 (hfold.1 hf)))

          · exfalso; word
      · iintro ⟨Hres, Hsr, HΦ, ⟨%tc, %pre, Ht, %Hinv⟩⟩
        obtain ⟨Hrt, Hpl, Hf2⟩ := Hinv
        wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
        iapply HΦ
        ipureintro
        have hjall : (strings.runeValues s').take (go.runes s').length = strings.runeValues s' :=
          List.take_of_length_le (Nat.le_of_eq (strings.runeValues_length s'))
        rw [hjall] at Hf2
        rw [heq]
        unfold strings.equalFold
        rw [Hrt, strings.forall₂_end_iff _ _ _ _ Hf2, strings.runeValues_eq_nil_iff]
        simp only [decide_eq_true_eq]
        constructor
        · intro h; apply List.eq_nil_of_length_eq_zero; word
        · intro h; subst h; rfl
    have hab := (strings.or_lt_128 a b).1 (by word)
    wp_if_destruct
    · -- equal bytes
      wp_for_post
      iframe
      iexists (i + W64 1)
      iframe
      ipureintro
      subst Hif
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]
      exact strings.asciiFoldPrefix_succ s t _ _ _ hpre ha hb hab.1 hab.2 (unicode.foldEquiv_refl _)
    have hne : a.toNat ≠ b.toNat := fun h => Hif (BitVec.eq_of_toNat_eq h.symm)
    -- `sr, tr` sorted, then the ASCII case rule
    rcases Nat.lt_or_gt_of_ne hne with hab' | hab'
    all_goals wp_if_destruct
    all_goals try (exfalso; word; done)
    all_goals repeat' (first | wp_if_destruct | wp_auto)
    all_goals first
      | (wp_for_post
         iframe
         iexists (i + W64 1)
         iframe
         ipureintro
         refine ⟨by word, by word, ?_⟩
         rw [show sint.nat (i + W64 1) = sint.nat i + 1 by word]
         refine strings.asciiFoldPrefix_succ s t _ _ _ hpre ha hb hab.1 hab.2 ?_
         first
           | exact (strings.byte_fold_iff _ _ hab' hab.2).1 ⟨by word, by word, by rfl⟩
           | exact unicode.foldEquiv_symm
               ((strings.byte_fold_iff _ _ hab' hab.1).1 ⟨by word, by word, by rfl⟩))
      | (iapply wp_for_post_return
         wp_auto
         iapply HΦ
         ipureintro
         simp only [Bool.false_eq_true, false_iff]
         refine strings.not_equalFold_at s t _ _ _ hpre ha hb hab.1 hab.2 (fun hf => ?_)
         first
           | (have := (strings.byte_fold_iff _ _ hab' hab.2).2 hf; word)
           | (have := (strings.byte_fold_iff _ _ hab' hab.1).2 (unicode.foldEquiv_symm hf); word))
  · -- the loop ran to the end: all bytes ASCII
    have hni : sint.nat i = min s.length t.length := by word
    rw [hni] at hpre
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %_
    iapply HΦ
    ipureintro
    rw [strings.equalFold_exhausted s t _ hpre rfl]
    simp only [decide_eq_true_eq]
    constructor
    · intro h; word
    · intro h; rw [h]

end proof

end Perennial
