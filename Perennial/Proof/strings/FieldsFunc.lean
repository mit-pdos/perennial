/-
The proof of `strings.FieldsFunc`.
-/
module

public import Perennial.Spec.strings.FieldsFunc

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

theorem strings.FieldsFunc.wp_proof : strings.FieldsFunc.spec (GF := GF) (hG := hG) := by
  intro s f p
  wp_start as #Hf
  wp_auto
  wp_apply wp_slice_make3 (V := strings.span) (W64 0) (W64 32) ⟨by decide, by decide⟩
    as %sp0 ⟨Hsp, Hcap, -⟩
  ihave Hcap := ownSliceCapZero_ownSliceCap $$ Hcap
  wp_apply (wp_string_for_range_len s _ (fun j => iprop(
      ∃ (spv : GoSlice) (spl : List strings.span) (stv : w64) (rv : w32) (ev : w64),
        "f" ∷ f_ptr ↦ f ∗ "spans" ∷ spans_ptr ↦ spv ∗ "Hsp" ∷ spv ↦* spl ∗
        "Hcap" ∷ ownSliceCap strings.span spv (DFrac.own 1) ∗
        "start" ∷ start_ptr ↦ stv ∗ "rune" ∷ rune_ptr ↦ rv ∗ "end" ∷ end_ptr ↦ ev ∗
        "%Hnn" ∷ ⌜∀ sp ∈ spl, 0 ≤ sint.Z sp.start' ∧ 0 ≤ sint.Z sp.end'⌝ ∗
        "%Heq" ∷ ⌜strings.fieldSpans p s.length (go.runes s) none =
          spl.map (fun sp => (sint.nat sp.start', sint.nat sp.end')) ++
          strings.fieldSpans p s.length ((go.runes s).drop j) (strings.stOpt stv)⌝)))
    $$ [f spans Hsp Hcap start rune «end»]
  · iexists _, _, _, _, _
    iframe
    ipureintro
    exact ⟨by simp, rfl⟩
  · imodintro
    iintro %j %k %rv %hk %hlen ⟨%spv, %spl, %stv, %rv0, %ev, f, spans, Hsp, Hcap, start, rune, «end», %Hnn, %Heq⟩
    wp_auto
    have hkl : k < s.length := (go.runes_mem s _ (List.mem_of_getElem? hk)).1
    have hdrop : (go.runes s).drop j = (k, rv) :: (go.runes s).drop (j + 1) := by
      obtain ⟨h, hx⟩ := List.getElem?_eq_some_iff.1 hk
      exact (List.drop_eq_getElem_cons h).trans (by rw [hx])
    rw [hdrop] at Heq
    wp_apply Hf $$ %rv
    cases hp : p rv
    all_goals wp_auto
    · -- `f(rune)` is false: a field starts here unless one already has
      wp_if_destruct
      · try wp_auto
        iapply forRangePostcondition_do
        iexists _, _, _, _, _
        iframe
        ipureintro
        try refine ⟨Hnn, ?_⟩
        rw [Heq]; congr 1
        have h1 : strings.stOpt stv = none := by
          unfold strings.stOpt; rw [ite_eq_right_of_eq_false _ _ (eq_false (by word))]
        have h2 : strings.stOpt (W64 (k : Int)) = some k := by
          unfold strings.stOpt
          rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]; congr 1; word
        rw [h1, h2]
        simp only [strings.fieldSpans, hp, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
      · try wp_auto
        iapply forRangePostcondition_do
        iexists _, _, _, _, _
        iframe
        ipureintro
        try refine ⟨Hnn, ?_⟩
        rw [Heq]; congr 1
        have h1 : strings.stOpt stv = some (sint.nat stv) := by
          unfold strings.stOpt; rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
        rw [h1]
        simp only [strings.fieldSpans, hp, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
    · -- `f(rune)` is true: the field being read, if any, ends here
      wp_if_destruct
      · wp_apply wp_slice_literal (V := strings.span) [strings.span.mk stv (W64 (k : Int))]
        isplitr
        · ipureintro; rfl
        iintro %sl2 ⟨Hsl2, -⟩
        wp_auto
        wp_apply wp_slice_append $$ [Hsp Hcap Hsl2] with %spv' ⟨Hsp, Hcap, -⟩
        · iframe
        try wp_auto
        iapply forRangePostcondition_do
        iexists _, _, _, _, _
        iframe
        ipureintro
        refine ⟨fun sp h => ?_, ?_⟩
        · rcases List.mem_append.1 h with h | h
          · exact Hnn sp h
          · simp only [List.mem_singleton] at h; subst h; exact ⟨by word, by word⟩
        have h1 : strings.stOpt stv = some (sint.nat stv) := by
          unfold strings.stOpt; rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
        have h2 : strings.stOpt (~~~stv) = none := by
          unfold strings.stOpt; rw [ite_eq_right_of_eq_false _ _ (eq_false (by word))]
        have hk64 : sint.nat (W64 (k : Int)) = k := by word
        rw [Heq, h1, h2]
        simp only [strings.fieldSpans, hp, ↓reduceIte, List.map_append, List.map_cons,
          List.map_nil, List.append_assoc, List.cons_append, List.nil_append, hk64]
      · try wp_auto
        iapply forRangePostcondition_do
        iexists _, _, _, _, _
        iframe
        ipureintro
        try refine ⟨Hnn, ?_⟩
        rw [Heq]; congr 1
        have h1 : strings.stOpt stv = none := by
          unfold strings.stOpt; rw [ite_eq_right_of_eq_false _ _ (eq_false (by word))]
        rw [h1]
        simp only [strings.fieldSpans, hp, ↓reduceIte]
  · iintro ⟨%spv, %spl, %stv, %rv0, %ev, f, spans, Hsp, Hcap, start, rune, «end», %Hnn, %Heq⟩
    rw [List.drop_length] at Heq
    wp_auto
    have hpw := go.runes_pairwise s
    wp_if_destruct
    all_goals first
      | (have Hpos : sint.Z (W64 0) ≤ sint.Z stv := Hif
         wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len with %hlen
         wp_apply wp_slice_literal (V := strings.span) [strings.span.mk stv (W64 (s.length : Int))]
         isplitr
         · ipureintro; rfl
         iintro %sl2 ⟨Hsl2, -⟩
         wp_auto
         wp_apply +noauto wp_slice_append $$ [Hsp Hcap Hsl2] with %spv' ⟨Hsp, Hcap, -⟩
         · iframe
         wp_pures
         wp_store
         have Hnn2 : ∀ sp ∈ spl ++ [strings.span.mk stv (W64 (s.length : Int))],
             0 ≤ sint.Z sp.start' ∧ 0 ≤ sint.Z sp.end' := by
           intro sp h
           rcases List.mem_append.1 h with h | h
           · exact Hnn sp h
           · simp only [List.mem_singleton] at h; subst h; exact ⟨by word, by word⟩
         have Hpairs : (spl ++ [strings.span.mk stv (W64 (s.length : Int))]).map
             (fun sp => (sint.nat sp.start', sint.nat sp.end')) =
             strings.fieldSpans p s.length (go.runes s) none := by
           have h1 : strings.stOpt stv = some (sint.nat stv) := by
             unfold strings.stOpt; rw [ite_eq_left_of_eq_true _ _ (eq_true (by word))]
           have hl64 : sint.nat (W64 (s.length : Int)) = s.length := by word
           rw [Heq, h1]
           simp only [strings.fieldSpans, List.map_append, List.map_cons, List.map_nil, hl64]
         generalize spl ++ [strings.span.mk stv (W64 (s.length : Int))] = spl2 at Hnn2 Hpairs ⊢
         generalize spv' = spv2 at ⊢)
      | (have Hneg : ¬ sint.Z (W64 0) ≤ sint.Z stv := Hif
         have Hpairs : spl.map (fun sp => (sint.nat sp.start', sint.nat sp.end')) =
             strings.fieldSpans p s.length (go.runes s) none := by
           have h1 : strings.stOpt stv = none := by
             unfold strings.stOpt; rw [ite_eq_right_of_eq_false _ _ (eq_false (by word))]
           rw [Heq, h1]
           simp only [strings.fieldSpans, List.append_nil]
         have Hnn2 := Hnn
         generalize spl = spl2 at Hnn2 Hpairs ⊢
         generalize spv = spv2 at ⊢)
    all_goals
      iclear start rune «end» f
      clear Heq Hnn
      ihave %Hl := ownSlice_len _ _ _ $$ Hsp
      try wp_pures
      try wp_auto
      wp_apply wp_slice_make2 (V := GoString) $$ [] as %a ⟨Ha, Hacap⟩
      · ipureintro; exact Hl.2
      try wp_auto
      have hl0 : ((sint.nat spv2.len : Nat) : Int) = sint.Z spv2.len := Int.toNat_of_nonneg Hl.2
      have hFS : (strings.fieldsFunc p s).length = spl2.length := by
        rw [strings.fieldsFunc, List.length_map, ← Hpairs, List.length_map]
      rw [← Hl.1, ← hFS]
      rename_i k_ptr
      irename : (k_ptr ↦ zero_val w64 : IProp GF) => k
      ihave IH : iprop(∃ (n kv : w64) (sv : strings.span),
          "i" ∷ i_ptr ↦ n ∗ "k" ∷ k_ptr ↦ kv ∗ "span" ∷ span_ptr ↦ sv ∗
          "Ha" ∷ a ↦* ((strings.fieldsFunc p s).take (sint.nat n) ++
              List.replicate ((strings.fieldsFunc p s).length - sint.nat n) (zero_val GoString)) ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ spl2.length⌝) $$ [i k span Ha]
      · iexists (W64 0), _, _
        simp only [show sint.nat (W64 0) = 0 from rfl, List.take_zero, List.nil_append,
          Nat.sub_zero]
        iframe
        ipureintro
        constructor <;> word
      wp_for IH
      wp_if_destruct
      · have Hlt' : sint.Z n < sint.Z spv2.len := by
          first | exact Hif | exact of_decide_eq_true (go.intoVal_inj Hif)
        have Hlt : (sint.Z n).toNat < spl2.length := by omega
        have Hx : spl2[(sint.Z n).toNat]? = some (spl2[(sint.Z n).toNat]'Hlt) :=
          List.getElem?_eq_getElem Hlt
        generalize spl2[(sint.Z n).toNat]'Hlt = x at Hx
        have hxnn := Hnn2 x (List.mem_of_getElem? Hx)
        have hFSi : (strings.fieldSpans p s.length (go.runes s) none)[(sint.Z n).toNat]? =
            some (sint.nat x.start', sint.nat x.end') := by
          rw [← Hpairs, List.getElem?_map, Hx]; rfl
        have hb := strings.fieldSpans_bounds p s.length (go.runes s) none (go.runes_pairwise s)
          (fun e he => (go.runes_mem s e he).1) (by simp) _ (List.mem_of_getElem? hFSi)
        simp only at hb
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, Hlt'⟩)]
        wp_apply wp_load_slice_index spv2 (sint.Z n) spl2 _ x Hn.1 $$ [Hsp] with Hsp
        · iframe; ipureintro; exact Hx
        try wp_auto
        have hs0 : ((sint.nat x.start' : Nat) : Int) = sint.Z x.start' := Int.toNat_of_nonneg hxnn.1
        have he0 : ((sint.nat x.end' : Nat) : Int) = sint.Z x.end' := Int.toNat_of_nonneg hxnn.2
        have hn0 : ((sint.nat n : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg Hn.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hxnn.1, by omega, by omega⟩)]
        ihave %Hal := ownSlice_len _ _ _ $$ Ha
        simp only [List.length_append, List.length_take, List.length_replicate] at Hal
        have ha0 : ((sint.nat a.len : Nat) : Int) = sint.Z a.len := Int.toNat_of_nonneg Hal.2
        have hai : sint.Z n < sint.Z a.len := by omega
        wp_auto
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨Hn.1, hai⟩)]
        have hval : List.take (sint.nat x.end' - sint.nat x.start') (List.drop (sint.nat x.start') s) =
            (strings.fieldsFunc p s)[sint.nat n]'(by omega) := by
          obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 hFSi
          simp only [strings.fieldsFunc, List.getElem_map]
          rw [h]
          exact (List.drop_take ..).symm
        rw [hval]
        wp_apply wp_store_slice_index a (sint.Z n) _ _ $$ [Ha] with Ha
        · iframe; ipureintro
          simp only [List.length_append, List.length_take, List.length_replicate]; omega
        rw [show (sint.Z n).toNat = sint.nat n from rfl,
          strings.take_replicate_set _ _ _ (by omega)]
        wp_for_post
        iframe
        iexists (n + W64 1), _, _
        rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word]
        iframe
        ipureintro
        constructor <;> word
      · have Hif' : ¬ sint.Z n < sint.Z spv2.len := by
          first | exact Hif | exact fun h => Hif (by rw [decide_eq_true h])
        have hn0 : ((sint.nat n : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg Hn.1
        have hend : sint.nat n = (strings.fieldsFunc p s).length := by omega
        try wp_auto
        rw [hend, List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]
        iapply HΦ
        iframe

end proof

end Perennial
