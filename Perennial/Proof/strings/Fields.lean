/-
The proof of `strings.Fields`.
-/
module

public import Perennial.Spec.strings.Fields
public import Perennial.Spec.strings.FieldsFunc
public import Perennial.Spec.unicode.IsSpace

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

-- The ASCII path's tail runs under `all_goals` for the first loop's two exits; the linters judge
-- a tactic by one of the two runs, and flag what only the other needs.
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
theorem strings.Fields.wp_proof
    (wp_FieldsFunc : strings.FieldsFunc.spec (GF := GF) (hG := hG))
    (wp_IsSpace : unicode.IsSpace.spec (GF := GF) (hG := hG)) :
    strings.Fields.spec (GF := GF) (hG := hG) := by
  intro s
  have hadd := strings.sint_add_one
  wp_start
  ihave #Hasc := strings.isInit_access $$ Hpkg
  iunfold strings.isInit at Hasc
  wp_auto
  ihave IH : iprop(∃ (k nv wv : w64) (sb : w8) (wb : Bool),
      "i" ∷ i_ptr ↦ k ∗ "n" ∷ n_ptr ↦ nv ∗ "wasSpace" ∷ wasSpace_ptr ↦ wv ∗
      "setBits" ∷ setBits_ptr ↦ sb ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ s.length ∧ wv = (if wb then W64 1 else W64 0) ∧
        0 ≤ sint.Z nv ∧ sint.Z nv ≤ sint.Z k ∧
        sint.Z nv + strings.fieldCount (s.drop (sint.nat k)) wb = strings.fieldCount s true ∧
        (uint.Z sb < 128 ↔ ∀ b ∈ s.take (sint.nat k), uint.Z b < 128)⌝) $$ [i n wasSpace setBits]
  · iexists (W64 0), (W64 0), (W64 1), (W8 0), true
    iframe
    ipureintro
    refine ⟨by word, by word, rfl, by word, by word, ?_, ?_⟩
    · rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]; simp
    · rw [show sint.nat (W64 0) = 0 from rfl, List.take_zero]
      exact ⟨fun _ b hb => by simp at hb, fun _ => by decide⟩
  wp_for IH
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %hlen
  obtain ⟨Hk0, HkL, Hwv, Hnv0, Hnvk, Hcnt, Hsb⟩ := Hk
  have hk0 : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg Hk0
  wp_if_destruct
  · have Hlt : sint.Z k < s.length := by
      have := of_decide_eq_true (go.intoVal_inj Hif); word
    have Hlt' : sint.nat k < s.length := by omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hk0), List.getElem?_eq_getElem Hlt']
    generalize hb : s[sint.nat k] = b
    wp_auto
    have hbi : sint.Z (W64 (uint.Z b)) = uint.Z b := by word
    have hidx : 0 ≤ sint.Z (W64 (uint.Z b)) ∧ sint.Z (W64 (uint.Z b)) < 256 := by
      rw [hbi]; constructor <;> word
    rw [ite_eq_left_of_eq_true _ _ (eq_true hidx)]
    icases array_acc (V := w8) (globalAddr asciiSpace) (sint.Z (W64 (uint.Z b))) DFrac.discard 256
      strings.asciiSpaceVal (if strings.isAsciiSpace b then W8 1 else W8 0) hidx.1
      (by rw [hbi]; exact strings.asciiSpaceVal_getElem? b) $$ Hasc with ⟨#Hel, -⟩
    wp_auto
    have hdrop : s.drop (sint.nat k) = b :: s.drop (sint.nat k + 1) := by
      rw [List.drop_eq_getElem_cons Hlt', hb]
    have htake : s.take (sint.nat k + 1) = s.take (sint.nat k) ++ [b] := by
      rw [List.take_succ_eq_append_getElem Hlt', hb]
    have hstep : wv &&& ~~~W64 (uint.Z (if strings.isAsciiSpace b then W8 1 else W8 0)) =
        W64 (if wb && !strings.isAsciiSpace b then 1 else 0) := by
      subst Hwv; cases wb <;> cases strings.isAsciiSpace b <;> decide
    have hwv' : W64 (uint.Z (if strings.isAsciiSpace b then W8 1 else W8 0)) =
        if strings.isAsciiSpace b then W64 1 else W64 0 := by
      cases strings.isAsciiSpace b <;> decide
    have hm : ∀ z : w8, uint.Z z < 128 ↔ z.msb = false := fun z => by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp only [uint.Z]; omega
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    rw [hstep, hwv']
    wp_for_post
    iframe
    iexists (k + W64 1), _, _, _, strings.isAsciiSpace b
    iframe
    ipureintro
    rw [hk1, htake]
    rw [hdrop] at Hcnt
    simp only [strings.fieldCount] at Hcnt
    have hnv1 : sint.Z (nv + W64 1) = sint.Z nv + 1 := by word
    have hnv0 : sint.Z (nv + W64 0) = sint.Z nv := by word
    have hkZ1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
    refine ⟨by omega, by omega, rfl, ?_, ?_, ?_, ?_⟩
    · cases (wb && !strings.isAsciiSpace b) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · cases (wb && !strings.isAsciiSpace b) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    · cases hc : (wb && !strings.isAsciiSpace b) <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at Hcnt ⊢ <;> omega
    · rw [hm, BitVec.msb_or, Bool.or_eq_false_iff, ← hm, ← hm, Hsb]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩ c (hc | rfl)
        · exact h1 c hc
        · exact h2
      · intro h
        exact ⟨fun c hc => h c (Or.inl hc), h b (Or.inr rfl)⟩
  · have Hif' : ¬ sint.Z k < sint.Z (W64 (s.length : Int)) := by
      first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
    have hkend : sint.nat k = s.length := by
      have : sint.Z (W64 (s.length : Int)) = s.length := by word
      omega
    rw [hkend, List.drop_length] at Hcnt
    rw [hkend, List.take_length] at Hsb
    simp only [strings.fieldCount] at Hcnt
    simp only [Hif', decide_false, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    wp_if_destruct
    · -- a non-ASCII byte: `FieldsFunc(s, unicode.IsSpace)`
      wp_apply wp_FieldsFunc s (functions unicode.IsSpace []) unicode.isSpace $$ []
        as %sl ⟨Hsl, Hcap⟩
      · iframe
        imodintro
        iintro %r
        imodintro
        iintro %Ψ - HΨ
        wp_apply wp_IsSpace
        iapply HΨ
        itrivial
      iapply HΦ
      iframe
    -- ASCII: the fast path
    have hasc : ∀ b ∈ s, uint.Z b < 128 := Hsb.1 (by word)
    rw [strings.splitFields_ascii s hasc]
    have hFlen : (strings.splitFieldsAscii s).length = sint.nat nv := by
      have this : (strings.splitFieldsAsciiAux s none).length = strings.fieldCount s true := by
        rw [strings.splitFieldsAsciiAux_length]; rfl
      have hnv0' : ((sint.nat nv : Nat) : Int) = sint.Z nv := Int.toNat_of_nonneg Hnv0
      unfold strings.splitFieldsAscii; rw [this]; omega
    generalize hF : strings.splitFieldsAscii s = F at hFlen
    wp_apply wp_slice_make2 (V := GoString) $$ [] as %a ⟨Ha, Hacap⟩
    · ipureintro; exact Hnv0
    rw [← hFlen]
    try wp_auto
    ihave IH1 : iprop(∃ (k : w64), "i" ∷ i_ptr ↦ k ∗
        "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ s.length ∧
          F = strings.splitFieldsAsciiAux (s.drop (sint.nat k)) none⌝) $$ [i]
    · iexists (W64 0); iframe; ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero, ← hF]; rfl
    wp_for IH1
    obtain ⟨Hk0', HkL', HF1⟩ := Hk
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with -
    wp_pures
    have hk0' : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg Hk0'
    have hLen : sint.Z (W64 (s.length : Int)) = s.length := by word
    by_cases hc : sint.Z k < sint.Z (W64 (s.length : Int))
    rotate_left
    simp only [hc, _root_.decide_false]
    have Hexit : ∀ h : sint.nat k < s.length, strings.isAsciiSpace (s[sint.nat k]'h) = false :=
      fun h => absurd h (by omega)
    wp_pures
    rotate_left
    simp only [hc, _root_.decide_true]
    have Hlt' : sint.nat k < s.length := by omega
    wp_auto
    rw [ite_eq_left_of_eq_true _ _ (eq_true Hk0'), List.getElem?_eq_getElem Hlt']
    generalize hb : s[sint.nat k] = b
    wp_auto
    wp_apply strings.wp_load_asciiSpace b
    · iexact Hasc
    cases hsp : strings.isAsciiSpace b
    case true =>
      simp (config := {decide := true}) only [↓reduceIte, Bool.not_false, _root_.decide_true,
        _root_.decide_false]
      wp_auto
      wp_for_post
      iframe
      iexists (k + W64 1)
      iframe
      ipureintro
      have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
      refine ⟨by word, by word, ?_⟩
      rw [hk1, HF1]
      exact strings.splitFieldsAsciiAux_drop_space s _ Hlt' (by rw [hb]; exact hsp)
    have Hexit : ∀ h : sint.nat k < s.length, strings.isAsciiSpace (s[sint.nat k]'h) = false :=
      fun _ => hb ▸ hsp
    simp only [Bool.false_eq_true, ↓reduceIte, _root_.decide_true, Bool.not_true]
    rotate_left
    all_goals
      have hff : ¬ (decide ((#false : val) = #true) = true) := fun h => by
        have := go.intoVal_inj (of_decide_eq_true h); simp at this
      rw [ite_eq_right_of_eq_false _ _ (eq_false hff)]
      clear hff
    all_goals try rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true rfl))]
    all_goals
      wp_auto
      rw [show F.length = F.length - sint.nat (W64 0) + 0 by rfl]
      ihave IH2 : iprop(∃ (k f m : w64), "i" ∷ i_ptr ↦ k ∗ "fieldStart" ∷ fieldStart_ptr ↦ f ∗
          "na" ∷ na_ptr ↦ m ∗
          "Ha" ∷ a ↦* (F.take (sint.nat m) ++ List.replicate (F.length - sint.nat m) (zero_val GoString)) ∗
          "%Hk" ∷ ⌜0 ≤ sint.Z f ∧ sint.Z f ≤ sint.Z k ∧ sint.Z k ≤ s.length ∧ 0 ≤ sint.Z m ∧
            sint.nat m ≤ F.length ∧
            F = F.take (sint.nat m) ++
              strings.splitFieldsAsciiAux (s.drop (sint.nat k)) (strings.fieldOpt s (sint.nat f) (sint.nat k)) ∧
            ∀ (h1 : sint.nat f = sint.nat k) (h2 : sint.nat k < s.length),
              strings.isAsciiSpace (s[sint.nat k]'h2) = false⌝) $$ [i fieldStart na Ha]
      · iexists k, k, (W64 0)
        iframe
        ipureintro
        have h00 : sint.nat (W64 0) = 0 := rfl
        refine ⟨Hk0', Int.le_refl _, HkL', by word, by rw [h00]; exact Nat.zero_le _, ?_,
          fun _ h2 => Hexit h2⟩
        rw [HF1]; unfold strings.fieldOpt
        rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl _)), h00, List.take_zero, List.nil_append]
      wp_for IH2
      clear Hexit HF1 hk0' Hk0' HkL'
      obtain ⟨Hf0, Hfk, HkL2, Hm0, HmF, HF2, Hnsp⟩ := Hk
      have Hk0 : 0 ≤ sint.Z k := by omega
      have hk0 : ((sint.nat k : Nat) : Int) = sint.Z k := Int.toNat_of_nonneg Hk0
      have hf0 : ((sint.nat f : Nat) : Int) = sint.Z f := Int.toNat_of_nonneg Hf0
      have hm0 : ((sint.nat m : Nat) : Int) = sint.Z m := Int.toNat_of_nonneg Hm0
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with -
      wp_if_destruct
      · have Hlt : sint.Z k < s.length := by
          have := of_decide_eq_true (go.intoVal_inj Hif); omega
        have Hlt' : sint.nat k < s.length := by omega
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 0 ≤ sint.Z k)),
          List.getElem?_eq_getElem Hlt']
        generalize hb : s[sint.nat k] = b
        wp_auto
        wp_apply strings.wp_load_asciiSpace b
        · iexact Hasc
        have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
        have hkZ1 : sint.Z (k + W64 1) = sint.Z k + 1 := by word
        cases hsp : strings.isAsciiSpace b
        case false =>
          simp only [Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
          wp_auto
          wp_for_post
          iframe
          iexists (k + W64 1), f, m
          iframe
          ipureintro
          rw [hk1]
          refine ⟨Hf0, by omega, by omega, Hm0, HmF, ?_, fun h1 _ => absurd h1 (by omega)⟩
          rw [← strings.fieldOpt_succ s _ _ (by omega) Hlt',
            ← strings.splitFieldsAsciiAux_drop_nonspace s _ Hlt' (by rw [hb]; exact hsp)]
          exact HF2
        -- a space ends the field `s[f:k]`
        have hsp' : strings.isAsciiSpace (s[sint.nat k]'Hlt') = true := by rw [hb]; exact hsp
        have hfk : sint.nat f < sint.nat k := by
          rcases Nat.lt_or_ge (sint.nat f) (sint.nat k) with h | h
          · exact h
          · have := Hnsp (by omega) Hlt'; rw [hsp'] at this; cases this
        have hw : strings.fieldOpt s (sint.nat f) (sint.nat k) =
            some ((s.drop (sint.nat f)).take (sint.nat k - sint.nat f)) := by
          unfold strings.fieldOpt; rw [ite_eq_left_of_eq_true _ _ (eq_true hfk)]
        rw [hw, strings.splitFieldsAsciiAux_drop_space_some s _ Hlt' hsp'] at HF2
        generalize hw' : (s.drop (sint.nat f)).take (sint.nat k - sint.nat f) = w at HF2
        have hmF : sint.nat m < F.length := by
          have := congrArg List.length HF2
          simp only [List.length_append, List.length_take, List.length_cons] at this; omega
        have hFm : F[sint.nat m]'hmF = w := by
          rw [List.getElem_of_eq HF2, List.getElem_append_right (by simp; omega)]
          simp [Nat.min_eq_left HmF]
        have hnvB : ((sint.nat nv : Nat) : Int) = sint.Z nv := Int.toNat_of_nonneg Hnv0
        obtain ⟨hmZ1, hm1⟩ := hadd m Hm0 (by omega)
        simp (config := {decide := true}) only [_root_.decide_false]
        wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hf0, Hfk, HkL2⟩), hw', ← hFm]
        ihave %Hal := ownSlice_len _ _ _ $$ Ha
        simp only [List.length_append, List.length_take, List.length_replicate] at Hal
        have ha0 : ((sint.nat a.len : Nat) : Int) = sint.Z a.len := Int.toNat_of_nonneg Hal.2
        have hai : sint.Z m < sint.Z a.len := by omega
        wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hm0, hai⟩)]
        wp_apply wp_store_slice_index a (sint.Z m) _ _ $$ [Ha] with Ha
        · iframe; ipureintro
          simp only [List.length_append, List.length_take, List.length_replicate]; omega
        rw [show (sint.Z m).toNat = sint.nat m from rfl, strings.take_replicate_set _ _ _ hmF]
        have HF3 : F = F.take (sint.nat m + 1) ++ strings.splitFieldsAsciiAux (s.drop (sint.nat k + 1)) none := by
          rw [List.take_succ_eq_append_getElem hmF, hFm, List.append_assoc, List.singleton_append]
          exact HF2
        clear HF2 hFm hw hw'
        try wp_auto
        ihave IH3 : iprop(∃ (k' : w64), "i" ∷ i_ptr ↦ k' ∗
            "%Hk'" ∷ ⌜sint.Z k + 1 ≤ sint.Z k' ∧ sint.Z k' ≤ s.length ∧
              strings.splitFieldsAsciiAux (s.drop (sint.nat k + 1)) none =
                strings.splitFieldsAsciiAux (s.drop (sint.nat k')) none⌝) $$ [i]
        · iexists (k + W64 1); iframe; ipureintro
          rw [hk1]; exact ⟨by omega, by omega, rfl⟩
        wp_for IH3
        obtain ⟨Hk1, Hk2, HF4⟩ := Hk'
        have Hk'0 : 0 ≤ sint.Z k' := by omega
        have hk'0 : ((sint.nat k' : Nat) : Int) = sint.Z k' := Int.toNat_of_nonneg Hk'0
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with -
        wp_pures
        by_cases hc : sint.Z k' < sint.Z (W64 (s.length : Int))
        rotate_left
        simp only [hc, _root_.decide_false]
        have Hexit : ∀ h : sint.nat k' < s.length, strings.isAsciiSpace (s[sint.nat k']'h) = false :=
          fun h => absurd h (by omega)
        wp_pures
        rotate_left
        simp only [hc, _root_.decide_true]
        have Hlt2 : sint.nat k' < s.length := by omega
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega : 0 ≤ sint.Z k')),
          List.getElem?_eq_getElem Hlt2]
        generalize hb2 : s[sint.nat k'] = b2
        wp_auto
        wp_apply strings.wp_load_asciiSpace b2
        · iexact Hasc
        cases hsp2 : strings.isAsciiSpace b2
        case true =>
          simp (config := {decide := true}) only [↓reduceIte, Bool.not_false, _root_.decide_true,
            _root_.decide_false]
          wp_auto
          wp_for_post
          iframe
          iexists (k' + W64 1)
          iframe
          ipureintro
          obtain ⟨hk'Z1, hk'1⟩ := hadd k' (by omega) (by omega)
          refine ⟨by omega, by omega, ?_⟩
          rw [hk'1, HF4]
          exact strings.splitFieldsAsciiAux_drop_space s _ Hlt2 (by rw [hb2]; exact hsp2)
        have Hexit : ∀ h : sint.nat k' < s.length, strings.isAsciiSpace (s[sint.nat k']'h) = false :=
          fun _ => hb2 ▸ hsp2
        simp only [Bool.false_eq_true, ↓reduceIte, _root_.decide_true, Bool.not_true]
        rotate_left
        all_goals
          have hff : ¬ (decide ((#false : val) = #true) = true) := fun h => by
            have := go.intoVal_inj (of_decide_eq_true h); simp at this
          rw [ite_eq_right_of_eq_false _ _ (eq_false hff)]
          clear hff
        all_goals try rw [ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true rfl))]
        all_goals
          wp_auto
          wp_for_post
          iframe
          iexists k', k', (m + W64 1)
          rw [hm1]
          iframe
          ipureintro
          refine ⟨by omega, Int.le_refl _, Hk2, by omega, by omega, ?_, fun _ h2 => Hexit h2⟩
          rw [HF4] at HF3
          unfold strings.fieldOpt
          rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.lt_irrefl _))]
          exact HF3
      -- the loop is done: the last field, `s[f:]`, if not empty
      have Hif' : ¬ sint.Z k < sint.Z (W64 (s.length : Int)) := fun h => Hif (by rw [decide_eq_true h])
      have hkend : sint.nat k = s.length := by omega
      simp only [Hif', decide_false, Bool.false_eq_true, ↓reduceIte, _root_.decide_true]
      rw [hkend, List.drop_length] at HF2
      wp_auto
      wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with -
      wp_if_destruct
      · have Hfl : sint.Z f < s.length := by omega
        have Hfl' : sint.nat f < s.length := by omega
        have hw : strings.fieldOpt s (sint.nat f) s.length =
            some ((s.drop (sint.nat f)).take (s.length - sint.nat f)) := by
          unfold strings.fieldOpt; rw [ite_eq_left_of_eq_true _ _ (eq_true Hfl')]
        rw [hw] at HF2
        simp only [strings.splitFieldsAsciiAux] at HF2
        generalize hw' : (s.drop (sint.nat f)).take (s.length - sint.nat f) = w at HF2
        have hmF : sint.nat m < F.length := by
          have := congrArg List.length HF2
          simp only [List.length_append, List.length_take, List.length_cons] at this; omega
        have hFm : F[sint.nat m]'hmF = w := by
          rw [List.getElem_of_eq HF2, List.getElem_append_right (by simp; omega)]
          simp [Nat.min_eq_left HmF]
        have hFl : F.length = sint.nat m + 1 := by
          have := congrArg List.length HF2
          simp only [List.length_append, List.length_take, List.length_singleton] at this; omega
        try wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with -
        try wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hf0, by omega, by omega⟩)]
        have hfin : ((sint.nat (W64 (s.length : Int)) : Nat)) = s.length := by
          show (sint.Z (W64 (s.length : Int))).toNat = s.length; rw [hLen]; simp
        rw [hfin, hw', ← hFm]
        ihave %Hal := ownSlice_len _ _ _ $$ Ha
        simp only [List.length_append, List.length_take, List.length_replicate] at Hal
        have ha0 : ((sint.nat a.len : Nat) : Int) = sint.Z a.len := Int.toNat_of_nonneg Hal.2
        have hai : sint.Z m < sint.Z a.len := by omega
        wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hm0, hai⟩)]
        wp_apply wp_store_slice_index a (sint.Z m) _ _ $$ [Ha] with Ha
        · iframe; ipureintro
          simp only [List.length_append, List.length_take, List.length_replicate]; omega
        rw [show (sint.Z m).toNat = sint.nat m from rfl, strings.take_replicate_set _ _ _ hmF,
          hFl, Nat.sub_self, List.replicate_zero, List.append_nil, ← hFl, List.take_length]
        wp_auto
        iapply HΦ
        iframe
      · have Hfl : ¬ sint.Z f < s.length := by
          first
            | omega
            | exact fun h => Hif (by rw [decide_eq_true (show sint.Z f < sint.Z (W64 (s.length : Int)) by omega)])
        have hw : strings.fieldOpt s (sint.nat f) s.length = none := by
          unfold strings.fieldOpt; rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
        rw [hw] at HF2
        simp only [strings.splitFieldsAsciiAux, List.append_nil] at HF2
        have hFl : F.length = sint.nat m := by
          have := congrArg List.length HF2
          simp only [List.length_take] at this; omega
        try wp_auto
        rw [hFl, Nat.sub_self, List.replicate_zero, List.append_nil, ← hFl, List.take_length]
        iapply HΦ
        iframe

/-! Unit tests of the spec. -/

example (wp_Fields : strings.Fields.spec (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (Val (@! strings.Fields)) (Val #(go!"  hello\tthere\ngeneral\rkenobi ")))
    {{ (sl : GoSlice), RET #sl;
        sl ↦* [go!"hello", go!"there", go!"general", go!"kenobi"] ∗
        ownSliceCap GoString sl (DFrac.own 1) }} := by
  iintro %Φ #Hinit HΦ
  wp_apply +noauto wp_Fields with %sl ⟨Hsl, Hcap⟩
  have h : strings.splitFields go!"  hello\tthere\ngeneral\rkenobi " =
      [go!"hello", go!"there", go!"general", go!"kenobi"] := by decide
  rw [h]
  iapply HΦ
  iframe

example (wp_Fields : strings.Fields.spec (GF := GF) (hG := hG)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (Val (@! strings.Fields)) (Val #(go!"hello world")))
    {{ (sl : GoSlice), RET #sl;
        sl ↦* [go!"hello", go!"world"] ∗
        ownSliceCap GoString sl (DFrac.own 1) }} := by
  iintro %Φ #Hinit HΦ
  wp_apply +noauto wp_Fields go!"hello world" with %sl ⟨Hsl, Hcap⟩
  have h : strings.splitFields go!"hello world" = [go!"hello", go!"world"] := by decide
  rw [h]
  iapply HΦ
  iframe

end proof

end Perennial
