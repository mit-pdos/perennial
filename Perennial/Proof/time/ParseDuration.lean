/-
The proof of `time.ParseDuration`.
-/
module

public import Perennial.Spec.time.ParseDuration
public import Perennial.Spec.time.leadingInt
public import Perennial.Spec.time.leadingFraction
public import Perennial.Spec.time.quote

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- What `ParseDuration` returns with a fresh error. -/
private theorem time.ParseDuration.post_err {s : GoString} (l : Loc) (msg : GoString) :
    (l ↦ time.parseDurationError.mk msg s : IProp GF) ⊢ ⌜W64 0 = W64 0⌝ ∗
      time.parseErrorOf (interface.mkOk (go.GoType.PointerType time.parseDurationError.ty) #l) s := by
  iintro Hl
  isplitr
  · ipureintro; rfl
  unfold time.parseErrorOf
  iexists l, msg
  iframe
  ipureintro; rfl

theorem time.ParseDuration.wp_proof
    (wp_quote : time.quote.spec (GF := GF) (hG := hG))
    (wp_leadingFraction : time.leadingFraction.spec (GF := GF) (hG := hG))
    (wp_leadingInt : time.leadingInt.spec (GF := GF) (hG := hG)) :
    time.ParseDuration.spec (GF := GF) (hG := hG) := by
  intro orig hlen
  wp_start
  ihave ⟨%mref, #Hmref, #Hmap⟩ := time.isPkgInit_unitMap $$ Hpkg
  have hlk := time.unitMapVal_lookup
  generalize time.unitMapVal = um at hlk ⊢
  wp_auto
  -- the sign
  wp_join iprop("s" ∷ s_ptr ↦ (time.splitSign orig).2 ∗ "neg" ∷ neg_ptr ↦ (time.splitSign orig).1)
    with [s neg] as ⟨s, neg⟩
  · obtain ⟨c, t, rfl⟩ : ∃ c t, orig = c :: t := by
      cases orig with
      | nil => exact absurd rfl Hif
      | cons c t => exact ⟨c, t, rfl⟩
    simp only [List.length_cons] at hlen
    simp only [List.getElem?_cons_zero, time.splitSign]
    wp_auto
    wp_if_destruct
    · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
      rw [ite_eq_left (by simp only [List.length_cons]; word), time.slice_tail _ _ (by omega)]
      wp_auto
      wp_join_done
    · wp_if_destruct
      · wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        rw [ite_eq_left (by simp only [List.length_cons]; word), time.slice_tail _ _ (by omega)]
        wp_auto
        rw [ite_eq_right Hif]
        wp_join_done
      · rename_i h1
        rw [ite_eq_right h1, ite_eq_right Hif]
        wp_join_done
  have hsl := time.splitSign_length_le orig
  have hmodel : time.parseDuration orig =
      time.parseUnsigned (time.splitSign orig).1 (time.splitSign orig).2 := rfl
  generalize (time.splitSign orig).2 = t at hsl hmodel ⊢
  generalize (time.splitSign orig).1 = neg at hmodel ⊢
  unfold time.parseUnsigned at hmodel
  wp_if_destruct
  · -- "0"
    iapply HΦ
    rw [hmodel, ite_eq_left rfl]
    ipureintro
    exact ⟨rfl, rfl⟩
  have h0 := Hif
  rw [ite_eq_right h0] at hmodel
  wp_if_destruct
  · -- nothing
    wp_alloc l as Hl
    wp_auto
    iapply HΦ
    have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := .inl (by rw [hmodel, ite_eq_left rfl])
    rcases hres with h | h <;> rw [h] <;> dsimp only
    · iapply time.ParseDuration.post_err l _ $$ Hl
    · itrivial
  have hne := Hif
  rw [ite_eq_right hne] at hmodel
  -- the loop over the components: what is left of the text, and their sum so far
  ihave HI : (∃ (t' : GoString) (k d : Nat), "s" ∷ s_ptr ↦ t' ∗ "d" ∷ d_ptr ↦ W64 (d : Int) ∗
      "%Hinv" ∷ ⌜t'.length ≤ k ∧ t'.length ≤ orig.length ∧ d ≤ 2 ^ 63 ∧
        (time.finishDur neg (time.durLoop k d t') = time.parseDuration orig ∨
          time.parseDuration orig = .inexact)⌝ : IProp GF) $$ [s d]
  · iexists t, t.length, 0
    iframe
    ipureintro
    exact ⟨Nat.le_refl _, hsl, by decide, .inl hmodel.symm⟩
  clear hsl hmodel h0 hne
  wp_for HI
  obtain ⟨hk, hto, hd, hR⟩ := Hinv
  wp_if_destruct
  rotate_left
  · -- the end of the text
    have ht : t' = [] := by
      cases t' with
      | nil => rfl
      | cons c t => exact absurd (by simp) Hif
    subst ht
    clear Hif
    simp only [_root_.decide_true, Bool.not_true, ↓reduceIte]
    rw [time.durLoop_nil] at hR
    wp_auto
    wp_if_destruct
    · wp_if_destruct
      · have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := by
          refine hR.imp_left fun hR => ?_
          rw [← hR]
          dsimp only [time.finishDur]
          rw [ite_eq_right (by decide), ite_eq_left (by revert Hif; word)]
        wp_alloc l as Hl
        wp_auto
        iapply HΦ
        rcases hres with h | h <;> rw [h] <;> dsimp only
        · iapply time.ParseDuration.post_err l _ $$ Hl
        · itrivial
      · iapply HΦ
        rcases hR with hR | hR
        · rw [← hR]
          dsimp only [time.finishDur]
          rw [ite_eq_right (by decide), ite_eq_right (by revert Hif; word)]
          dsimp only
          ipureintro
          exact ⟨rfl, rfl⟩
        · rw [hR]; dsimp only; itrivial
    · -- negated
      iapply HΦ
      rcases hR with hR | hR
      · rw [← hR]
        dsimp only [time.finishDur]
        rw [ite_eq_left rfl]
        dsimp only
        ipureintro
        exact ⟨by word, rfl⟩
      · rw [hR]; dsimp only; itrivial
  obtain ⟨c, t2, rfl⟩ : ∃ c t2, t' = c :: t2 := by
    cases t' with
    | nil => exact absurd Hif (by simp only [_root_.decide_true, Bool.not_true, intoVal_eq_iff]; decide)
    | cons c t => exact ⟨c, t, rfl⟩
  try clear Hif
  -- on an error of this component: the model's error too, or no claim
  have Herr : time.parseComp (c :: t2) = .err ∨ time.parseComp (c :: t2) = .inexact →
      time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := by
    intro h
    rcases hR with hR | hR
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      rw [← hR, time.durLoop]
      rcases h with h | h <;> rw [h]
      · exact .inl rfl
      · exact .inr rfl
    · exact .inr hR
  have Hinex : time.parseComp (c :: t2) = .inexact → time.parseDuration orig = .inexact := by
    intro h
    rcases hR with hR | hR
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
      rw [← hR, time.durLoop, h]
      rfl
    · exact hR
  -- the component starts with a digit or a period
  simp only [List.getElem?_cons_zero]
  wp_join (v := #(decide (c = W8 46 ∨ time.isDecDigit c = true))) iprop("s" ∷ s_ptr ↦ (c :: t2 : GoString))
    at (if: _ then #true else _) with [s] as s
  · have hdg := time.isDecDigit_iff c
    have hc : uint.Z c = (c.toNat : Int) := rfl
    wp_auto
    wp_if_destruct
    · simp only [_root_.true_or, _root_.decide_true]
      wp_join_done
    have h46 := Hif
    wp_if_destruct
    · rw [decide_eq_decide.2 (show uint.Z c ≤ uint.Z (W8 57) ↔ c = W8 46 ∨ time.isDecDigit c = true by
        rw [hdg, or_iff_right h46]; revert Hif; word)]
      wp_join_done
    · rw [_root_.decide_eq_false (show ¬ (c = W8 46 ∨ time.isDecDigit c = true) by
        rw [hdg, or_iff_right h46]; revert Hif; word)]
      wp_join_done
  by_cases hc0 : c = W8 46 ∨ time.isDecDigit c = true
  rotate_left
  · -- not a number
    simp only [hc0, _root_.decide_false]
    wp_auto
    have h : time.parseComp (c :: t2) = .err := by
      obtain ⟨h1, h2⟩ := _root_.not_or.1 hc0
      simp only [time.parseComp, List.takeWhile_cons, List.dropWhile_cons, h2, Bool.false_eq_true,
        ↓reduceIte, time.splitFrac, h1, _root_.and_self]
    wp_alloc l as Hl
    wp_auto
    wp_for_post
    iapply HΦ
    have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := Herr (.inl h)
    rcases hres with h | h <;> rw [h] <;> dsimp only
    · iapply time.ParseDuration.post_err l _ $$ Hl
    · itrivial
  simp only [hc0, _root_.decide_true]
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  wp_apply wp_leadingInt $$ Hpkg as %v %s1 %lerr %hLI
  -- the model's reading of the component
  obtain ⟨ds, hds⟩ : ∃ ds, ds = (c :: t2 : GoString).takeWhile time.isDecDigit := ⟨_, rfl⟩
  obtain ⟨s1', hs1'⟩ : ∃ s1', s1' = (c :: t2 : GoString).dropWhile time.isDecDigit := ⟨_, rfl⟩
  obtain ⟨fs, s2, hs2⟩ : ∃ fs s2, time.splitFrac s1' = (fs, s2) := ⟨_, _, rfl⟩
  have hpc : time.parseComp (c :: t2) = if ds = [] ∧ fs = [] then .err else
      match time.unitNanos (s2.takeWhile time.isUnitByte) with
      | none => .err
      | some n => time.compValue ds fs n (s2.dropWhile time.isUnitByte) := by
    unfold time.parseComp
    simp only [← hds, ← hs1', hs2]
    rfl
  have hlen1 : (c :: t2).length = ds.length + s1'.length := by
    rw [hds, hs1', ← List.length_append, List.takeWhile_append_dropWhile]
  rw [← hds, ← hs1'] at hLI
  by_cases hbig : time.digitsNat ds ≤ 2 ^ 63
  rotate_left
  · -- the integer part is more than `2 ^ 63`
    rw [ite_eq_right hbig] at hLI
    obtain ⟨-, -, hne⟩ := hLI
    have h : time.parseComp (c :: t2) = .err := by
      rw [hpc]
      split
      · rfl
      split
      · rfl
      rename_i n hn
      have hn1 := (time.unitNanos_bytes hn).2.2.1
      have := Nat.le_mul_of_pos_right (time.digitsNat ds) hn1
      unfold time.compValue
      rw [ite_eq_left (by omega)]
    cases lerr with
    | nil => exact absurd rfl hne
    | ok e =>
      wp_auto
      wp_alloc l as Hl
      wp_auto
      wp_for_post
      iapply HΦ
      have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := Herr (.inl h)
      rcases hres with h | h <;> rw [h] <;> dsimp only
      · iapply time.ParseDuration.post_err l _ $$ Hl
      · itrivial
  rw [ite_eq_left hbig] at hLI
  obtain ⟨rfl, rfl, rfl⟩ := hLI
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  have hlo : orig.length < 2 ^ 63 := by omega
  have hpre : decide (W64 ((c :: t2).length : Int) = W64 (s1.length : Int)) = decide (ds = []) := by
    refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
    · refine List.eq_nil_of_length_eq_zero ?_
      have h1 : sint.nat (W64 ((c :: t2).length : Int)) = sint.nat (W64 (s1.length : Int)) := by rw [h]
      rw [show sint.nat (W64 ((c :: t2).length : Int)) = (c :: t2).length by clear h h1; word,
        show sint.nat (W64 (s1.length : Int)) = s1.length by clear h h1; word] at h1
      omega
    · rw [hlen1, h, List.length_nil, Nat.zero_add]
  rw [hpre]
  -- the fraction
  wp_join iprop(∃ (f scale : w64), "f" ∷ f_ptr ↦ f ∗ "scale" ∷ scale_ptr ↦ scale ∗ "s" ∷ s_ptr ↦ s2 ∗
      "post" ∷ post_ptr ↦ (!decide (fs = [])) ∗
      "%Hfr" ∷ ⌜time.fracOf fs f scale⌝)
    at next with [f scale s post] as ⟨%f, %scale, f, scale, s, post, %Hfr⟩
  · have h1 : ieee754.binary64.decode (W64 4607182418800017408) = .finite false ((10 ^ 0 : Nat) : Rat) := by
      decide +kernel
    cases s1 with
    | nil =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs2
      simp only [_root_.decide_true, Bool.not_true]
      wp_auto
      wp_join_done
      iexists _, _
      iframe
      ipureintro
      exact ⟨fun _ => rfl, fun _ => h1⟩
    | cons x s3 =>
      have hl3 : s3.length + 1 < 2 ^ 63 := by simp only [List.length_cons] at hlen1 hto; omega
      rw [_root_.decide_eq_false (List.cons_ne_nil x s3)]
      wp_auto
      try simp only [List.getElem?_cons_zero]
      try wp_auto
      wp_if_destruct
      · simp only [time.splitFrac, ↓reduceIte, Prod.mk.injEq] at hs2
        obtain ⟨hfs, rfl⟩ := hs2
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        rw [ite_eq_left (by simp only [List.length_cons]; word), time.slice_tail _ _ hl3]
        wp_auto
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        wp_apply wp_leadingFraction as %f %scale %rem ⟨%hrem, %hf, %hsc⟩
        subst hrem
        wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
        rw [hfs] at hf hsc
        have hl4 : s3.length = fs.length + (s3.dropWhile time.isDecDigit).length := by
          rw [← hfs, ← List.length_append, List.takeWhile_append_dropWhile]
        have hpost : decide (W64 (s3.length : Int) =
            W64 ((s3.dropWhile time.isDecDigit).length : Int)) = decide (fs = []) := by
          refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
          · refine List.eq_nil_of_length_eq_zero ?_
            have h1 : sint.nat (W64 (s3.length : Int)) =
                sint.nat (W64 ((s3.dropWhile time.isDecDigit).length : Int)) := by rw [h]
            rw [show sint.nat (W64 (s3.length : Int)) = s3.length by clear h h1; word,
              show sint.nat (W64 ((s3.dropWhile time.isDecDigit).length : Int)) =
                (s3.dropWhile time.isDecDigit).length by clear h h1; word] at h1
            omega
          · rw [hl4, h, List.length_nil, Nat.zero_add]
        rw [hpost]
        wp_join_done
        iexists _, _
        iframe
        ipureintro
        exact ⟨hf, hsc⟩
      · simp only [time.splitFrac, Hif, ↓reduceIte, Prod.mk.injEq] at hs2
        obtain ⟨rfl, rfl⟩ := hs2
        wp_join_done
        iexists _, _
        iframe
        ipureintro
        exact ⟨fun _ => rfl, fun _ => h1⟩
  have hs2l : s2.length ≤ s1.length := by have := time.splitFrac_length_le s1; rwa [hs2] at this
  have hfsd : ∀ c ∈ fs, time.isDecDigit c = true := by
    have := time.splitFrac_digits s1; rwa [hs2] at this
  wp_join (v := #(decide (ds = [] ∧ fs = []))) at (if: _ then _ else #false) with [post]
  · by_cases h1 : ds = [] <;> by_cases h2 : fs = [] <;> simp only [h1, h2, _root_.decide_true,
      _root_.decide_false, Bool.not_true, Bool.not_false, _root_.and_true, _root_.and_false] <;>
      wp_auto <;> wp_join_done
  by_cases hnd : ds = [] ∧ fs = []
  · -- no digits
    simp only [hnd, _root_.and_self, _root_.decide_true]
    wp_auto
    have h : time.parseComp (c :: t2) = .err := by rw [hpc, ite_eq_left hnd]
    wp_alloc l as Hl
    wp_auto
    wp_for_post
    iapply HΦ
    have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := Herr (.inl h)
    rcases hres with h | h <;> rw [h] <;> dsimp only
    · iapply time.ParseDuration.post_err l _ $$ Hl
    · itrivial
  simp only [hnd, _root_.decide_false]
  rw [ite_eq_right hnd] at hpc
  wp_auto
  -- the unit
  obtain ⟨u, hu⟩ : ∃ u, u = s2.takeWhile time.isUnitByte := ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ : ∃ rest, rest = s2.dropWhile time.isUnitByte := ⟨_, rfl⟩
  have hur : s2 = u ++ rest := by rw [hu, hrest, List.takeWhile_append_dropWhile]
  rw [← hu, ← hrest] at hpc
  have hs2o : s2.length ≤ orig.length := by omega
  wp_join iprop("i" ∷ i_ptr ↦ W64 (u.length : Int) ∗ "s" ∷ s_ptr ↦ s2) at next with [i s] as ⟨i, s⟩
  · ihave HI : (∃ j : Nat, "i" ∷ i_ptr ↦ W64 (j : Int) ∗
        "%Hj" ∷ ⌜j ≤ s2.length ∧ ∀ b ∈ s2.take j, time.isUnitByte b = true⌝ : IProp GF) $$ [i]
    · iexists 0
      iframe
      ipureintro
      exact ⟨Nat.zero_le _, by simp⟩
    wp_for HI
    obtain ⟨Hj1, Hj2⟩ := Hj
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    have hju : (∀ b, s2[j]? = some b → time.isUnitByte b = false) → j = u.length := by
      intro h
      rw [hu, (time.takeWhile_eq_take s2 j Hj2 h).1, List.length_take_of_le Hj1]
    by_cases Hlt : j < s2.length
    · obtain ⟨b, Hb⟩ : ∃ b, s2[j]? = some b := ⟨_, List.getElem?_eq_getElem Hlt⟩
      have Hk : sint.nat (W64 (j : Int)) = j := by word
      have Hk0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
      rw [_root_.decide_eq_true (show sint.Z (W64 (j : Int)) < sint.Z (W64 (s2.length : Int)) by word)]
      simp only [_root_.decide_true, ↓reduceIte]
      wp_auto
      simp only [Hk, Hk0, ↓reduceIte, Hb]
      wp_auto
      wp_join (v := #(!time.isUnitByte b)) at (if: _ then #true else _) with [c]
      · have hdg := time.isDecDigit_iff b
        have hc : uint.Z b = (b.toNat : Int) := rfl
        have hiu : (!time.isUnitByte b) = decide (b = W8 46 ∨ time.isDecDigit b = true) := by
          simp only [time.isUnitByte, Bool.not_not]
          by_cases h1 : b = W8 46 <;> cases h2 : time.isDecDigit b <;> simp [h1]
        rw [hiu]
        wp_if_destruct
        · simp only [_root_.true_or, _root_.decide_true]
          wp_join_done
        have h46 := Hif
        wp_if_destruct
        · rw [decide_eq_decide.2 (show uint.Z b ≤ uint.Z (W8 57) ↔
              b = W8 46 ∨ time.isDecDigit b = true by
            rw [hdg, or_iff_right h46]; revert Hif; word)]
          wp_join_done
        · rw [_root_.decide_eq_false (show ¬ (b = W8 46 ∨ time.isDecDigit b = true) by
            rw [hdg, or_iff_right h46]; revert Hif; word)]
          wp_join_done
      cases hub : time.isUnitByte b
      · -- the unit ends
        simp only [Bool.not_false]
        wp_auto
        wp_for_post
        rw [hju (fun b' h => by rw [Hb] at h; cases h; exact hub)]
        iframe
        ipureintro; rfl
      · simp only [Bool.not_true]
        wp_auto
        wp_for_post
        iframe
        iexists j + 1
        rw [show W64 (j : Int) + W64 1 = W64 ((j + 1 : Nat) : Int) by word]
        iframe
        ipureintro
        exact ⟨Hlt, (time.take_succ_all s2 j b Hb Hj2 hub).2⟩
    · have Hje : j = u.length := hju (fun b h => by
        rw [List.getElem?_eq_none (by omega)] at h; cases h)
      rw [_root_.decide_eq_false (show ¬ sint.Z (W64 (j : Int)) < sint.Z (W64 (s2.length : Int)) by word)]
      rw [ite_eq_right (by simp only [intoVal_eq_iff]; decide), ite_eq_left (by simp), Hje]
      iframe
  have hul : s2.length = u.length + rest.length := by rw [hur, List.length_append]
  by_cases hu0 : u = []
  · -- no unit
    have h : time.parseComp (c :: t2) = .err := by rw [hpc, hu0]; rfl
    rw [_root_.decide_eq_true (show W64 (u.length : Int) = W64 0 by rw [hu0]; rfl)]
    wp_auto
    wp_alloc l as Hl
    wp_auto
    wp_for_post
    iapply HΦ
    have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := Herr (.inl h)
    rcases hres with h | h <;> rw [h] <;> dsimp only
    · iapply time.ParseDuration.post_err l _ $$ Hl
    · itrivial
  have hu1 := List.length_pos_iff.2 hu0
  rw [_root_.decide_eq_false (show ¬ W64 (u.length : Int) = W64 0 by
    intro h; have := congrArg sint.Z h; revert this; word)]
  wp_auto
  have hulen : sint.nat (W64 (u.length : Int)) = u.length := by word
  have htk : (s2.drop 0).take (u.length - 0) = u := by rw [hur]; simp
  have hdr : s2.drop u.length = rest := by rw [hur]; simp
  rw [ite_eq_left (by word), hulen, htk]
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  rw [ite_eq_left (by word), time.slice_to_end s2 u.length (by omega) (by omega), hdr]
  wp_auto
  wp_apply wp_map_lookup2 $$ Hmap as -
  rw [hlk]
  cases hn : time.unitNanos u with
  | none =>
    have h : time.parseComp (c :: t2) = .err := by rw [hpc, hn]
    simp only [Option.map_none, Option.getD_none, Option.isSome_none]
    wp_auto
    wp_apply wp_quote u (by omega) as %q -
    wp_alloc l as Hl
    wp_auto
    wp_for_post
    iapply HΦ
    have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := Herr (.inl h)
    rcases hres with h | h <;> rw [h] <;> dsimp only
    · iapply time.ParseDuration.post_err l _ $$ Hl
    · itrivial
  | some n =>
  rw [hn] at hpc
  dsimp only at hpc
  obtain ⟨-, -, hn1, hn2⟩ := time.unitNanos_bytes hn
  simp only [Option.map_some, Option.getD_some, Option.isSome_some]
  wp_auto
  -- the sum with this component
  have Hok : ∀ x : w64, (time.parseComp (c :: t2) = .ok x.toNat rest ∨
      time.parseDuration orig = .inexact) →
      (2 ^ 63 < uint.Z (W64 (d : Int) + x) →
        time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact) ∧
      (¬ 2 ^ 63 < uint.Z (W64 (d : Int) + x) → ∃ k', rest.length ≤ k' ∧
        (time.finishDur neg (time.durLoop k' (uint.nat (W64 (d : Int) + x)) rest) =
            time.parseDuration orig ∨ time.parseDuration orig = .inexact)) := by
    intro x hx
    have hs : (d + x.toNat) % 2 ^ 64 = uint.nat (W64 (d : Int) + x) := by
      have : uint.nat x = x.toNat := rfl
      rw [← this]; clear this hx; word
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    have hkr : rest.length ≤ k' := by omega
    have hz : uint.Z (W64 (d : Int) + x) = (uint.nat (W64 (d : Int) + x) : Int) := by word
    rcases hx with hx | hx
    · rcases hR with hR | hR
      · rw [time.durLoop, hx] at hR
        dsimp only at hR
        rw [hs] at hR
        constructor
        · intro h
          rw [ite_eq_left (by omega)] at hR
          exact .inl hR.symm
        · intro h
          rw [ite_eq_right (by omega)] at hR
          exact ⟨k', hkr, .inl hR⟩
      · exact ⟨fun _ => .inr hR, fun _ => ⟨k', hkr, .inr hR⟩⟩
    · exact ⟨fun _ => .inr hx, fun _ => ⟨k', hkr, .inr hx⟩⟩
  have Hsum : ∀ x : w64, W64 (d : Int) + x = W64 (uint.nat (W64 (d : Int) + x) : Int) := by
    intro x; word
  -- the integer part, in nanoseconds
  have hnt : (W64 (n : Int)).toNat = n := by
    have : uint.nat (W64 (n : Int)) = n := by word
    exact this
  have hdiv : uint.Z (W64 9223372036854775808 / W64 (n : Int)) = (2 ^ 63 / n : Nat) := by
    show (((W64 9223372036854775808 / W64 (n : Int)).toNat : Nat) : Int) = _
    rw [BitVec.toNat_udiv, hnt]
    rfl
  have hdsz : uint.Z (W64 (time.digitsNat ds : Int)) = (time.digitsNat ds : Int) := by word
  have hgt : 2 ^ 63 / n < time.digitsNat ds ↔ 2 ^ 63 < time.digitsNat ds * n :=
    Nat.div_lt_iff_lt_mul hn1
  rw [ite_eq_right (show ¬ uint.Z (W64 (n : Int)) = 0 by word)]
  wp_auto
  wp_if_destruct
  · have h : time.parseComp (c :: t2) = .err := by
      rw [hdiv, hdsz] at Hif
      rw [hpc, time.compValue, ite_eq_left (hgt.1 (by omega))]
    wp_alloc l as Hl
    wp_auto
    wp_for_post
    iapply HΦ
    have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := Herr (.inl h)
    rcases hres with h | h <;> rw [h] <;> dsimp only
    · iapply time.ParseDuration.post_err l _ $$ Hl
    · itrivial
  have hle : time.digitsNat ds * n ≤ 2 ^ 63 := by
    rw [hdiv, hdsz] at Hif
    refine Nat.le_of_not_lt fun h => ?_
    have := hgt.2 h
    omega
  have hmul : W64 (time.digitsNat ds : Int) * W64 (n : Int) = W64 ((time.digitsNat ds * n : Nat) : Int) := by
    rw [Int.natCast_mul]; exact (BitVec.ofInt_mul _ _).symm
  rw [hmul]
  have hvt : (W64 ((time.digitsNat ds * n : Nat) : Int)).toNat = time.digitsNat ds * n := by
    have : uint.nat (W64 ((time.digitsNat ds * n : Nat) : Int)) = time.digitsNat ds * n := by
      generalize time.digitsNat ds * n = m at hle ⊢; word
    exact this
  obtain ⟨Hf1, Hf2⟩ := Hfr
  have hflt := time.digitsNat_lt fs hfsd
  wp_if_destruct
  · -- a fraction that is not zero
    wp_apply wp_float64_div as %q %Hq
    wp_apply wp_float64_mul as %p %Hp
    wp_apply wp_float64_to_uint64 as %x %Hx
    have H : time.parseDuration orig = .inexact ∨ time.parseComp (c :: t2) =
        (if 2 ^ 63 < uint.Z (W64 ((time.digitsNat ds * n : Nat) : Int) + x) then .err
          else .ok (W64 ((time.digitsNat ds * n : Nat) : Int) + x).toNat rest) := by
      by_cases hz : time.digitsNat fs = 0
      · exfalso
        revert Hif
        rw [Hf1 (.inr hz), hz]
        decide
      by_cases hdv : 10 ^ fs.length ∣ n
      · right
        have h10 := Nat.le_of_dvd hn1 hdv
        have h15 : fs.length ≤ 15 := by
          refine Nat.le_of_not_lt fun h => ?_
          have : 10 ^ 16 ≤ 10 ^ fs.length := Nat.pow_le_pow_right (by decide) h
          omega
        have hft : f.toNat = time.digitsNat fs := by
          rw [Hf1 (.inl h15)]
          have : uint.nat (W64 (time.digitsNat fs : Int)) = time.digitsNat fs := by word
          exact this
        obtain ⟨h1, h2⟩ := time.float_frac hflt hdv hn1 hn2 hft hnt (Hf2 h15) Hq Hp
        have hxv := Hx _ h1 (Int.natCast_nonneg _) (by omega)
        rw [hpc, time.compValue, ite_eq_right (by omega), ite_eq_right (fun h => h.2 hdv)]
        generalize time.digitsNat fs * (n / 10 ^ fs.length) = F at h1 h2 hxv ⊢
        generalize time.digitsNat ds * n = D at hle ⊢
        rw [hxv]
        have e1 : uint.Z (W64 (D : Int) + W64 (F : Int)) = ((D + F : Nat) : Int) := by word
        have e2 : (W64 (D : Int) + W64 (F : Int)).toNat = D + F := by
          have : uint.nat (W64 (D : Int) + W64 (F : Int)) = D + F := by word
          exact this
        rw [e1, e2]
        by_cases h : 2 ^ 63 < D + F
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      · left
        refine Hinex ?_
        rw [hpc, time.compValue, ite_eq_right (by omega), ite_eq_left ⟨hz, hdv⟩]
    generalize W64 ((time.digitsNat ds * n : Nat) : Int) + x = V at H ⊢
    wp_if_destruct
    · -- too large with the fraction
      wp_alloc l as Hl
      wp_auto
      wp_for_post
      iapply HΦ
      have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := by
        rcases H with H | H
        · exact .inr H
        · rw [ite_eq_left (by revert Hif; word)] at H; exact Herr (.inl H)
      rcases hres with h | h <;> rw [h] <;> dsimp only
      · iapply time.ParseDuration.post_err l _ $$ Hl
      · itrivial
    have H' : time.parseComp (c :: t2) = .ok V.toNat rest ∨ time.parseDuration orig = .inexact := by
      rcases H with H | H
      · exact .inr H
      · rw [ite_eq_right (by revert Hif; word)] at H; exact .inl H
    wp_if_destruct
    · -- the sum is too large
      wp_alloc l as Hl
      wp_auto
      wp_for_post
      iapply HΦ
      have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := (Hok _ (H')).1 (by revert Hif; word)
      rcases hres with h | h <;> rw [h] <;> dsimp only
      · iapply time.ParseDuration.post_err l _ $$ Hl
      · itrivial
    · wp_for_post
      iframe
      obtain ⟨k', hk', hR'⟩ := (Hok _ (H')).2 (by revert Hif; word)
      rw [Hsum]
      iexists rest, k', _
      iframe
      ipureintro
      exact ⟨hk', by omega, by revert Hif; word, hR'⟩
  · -- no fraction, or zero
    have H' : time.parseComp (c :: t2) =
          .ok (W64 ((time.digitsNat ds * n : Nat) : Int)).toNat rest ∨
        time.parseDuration orig = .inexact := by
      have hf0 : f = W64 0 := by revert Hif; word
      by_cases hz : time.digitsNat fs = 0
      · left
        rw [hvt, hpc, time.compValue_ok (.inl hz) (by rw [hz]; omega), hz, Nat.zero_mul, Nat.add_zero]
      by_cases hdv : 10 ^ fs.length ∣ n
      · exfalso
        have h10 := Nat.le_of_dvd hn1 hdv
        have h15 : fs.length ≤ 15 := by
          refine Nat.le_of_not_lt fun h => ?_
          have : 10 ^ 16 ≤ 10 ^ fs.length := Nat.pow_le_pow_right (by decide) h
          omega
        have h1 := Hf1 (.inl h15)
        rw [hf0] at h1
        have h2 := congrArg uint.Z h1
        revert h2; word
      · right
        refine Hinex ?_
        rw [hpc, time.compValue, ite_eq_right (by omega), ite_eq_left ⟨hz, hdv⟩]
    wp_if_destruct
    · -- the sum is too large
      wp_alloc l as Hl
      wp_auto
      wp_for_post
      iapply HΦ
      have hres : time.parseDuration orig = .err ∨ time.parseDuration orig = .inexact := (Hok _ (H')).1 (by revert Hif; word)
      rcases hres with h | h <;> rw [h] <;> dsimp only
      · iapply time.ParseDuration.post_err l _ $$ Hl
      · itrivial
    · wp_for_post
      iframe
      obtain ⟨k', hk', hR'⟩ := (Hok _ (H')).2 (by revert Hif; word)
      rw [Hsum]
      iexists rest, k', _
      iframe
      ipureintro
      exact ⟨hk', by omega, by revert Hif; word, hR'⟩

end proof

end Perennial
