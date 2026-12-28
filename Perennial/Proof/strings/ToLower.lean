/-
The proof of `strings.ToLower`.
-/
module

public import Perennial.Spec.strings.ToLower
public import Perennial.Spec.strings.Builder__Grow
public import Perennial.Spec.strings.Builder__String
public import Perennial.Spec.strings.Builder__WriteByte
public import Perennial.Spec.strings.Builder__WriteString
public import Perennial.Proof.strings.BuilderBasics
public import Perennial.Proof.strings.ToLowerDefs
public import Perennial.Spec.strings.Map
public import Perennial.Spec.unicode.ToLower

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

/-- `c` is a letter `A` to `Z`. -/
private def strings.ToLower.isUpper (c : w8) : Bool := decide (65 ≤ c.toNat ∧ c.toNat ≤ 90)

namespace strings.ToLower

private theorem low_of_not {c : w8} (h : isUpper c = false) : asciiLower c = c := by
  simp only [isUpper, decide_eq_false_iff_not] at h
  rw [asciiLower, ite_eq_right h]

private theorem low_of_upper {c : w8} (h : isUpper c = true) : asciiLower c = c + 32 := by
  simp only [isUpper, decide_eq_true_eq] at h
  rw [asciiLower, ite_eq_left h]

private theorem map_low_of_not (s : GoString) (h : s.any isUpper = false) : s.map asciiLower = s :=
  (List.map_congr_left fun c hc =>
    low_of_not (by simpa using List.any_eq_false.1 h c hc)).trans (List.map_id s)

private theorem take_succ_of {s : GoString} {j : Nat} {c : w8} (h : s[j]? = some c) :
    s.take (j + 1) = s.take j ++ [c] := by
  rw [List.take_add_one, h]; rfl

/-- The text written so far, with the run `s[p:j]` not yet written, one byte later. -/
private theorem step {s : GoString} {p j : Nat} {c : w8} (h : s[j]? = some c) (hp : p ≤ j)
    (H : (s.take j).map asciiLower = (s.take p).map asciiLower ++ (s.drop p).take (j - p)) (hc : isUpper c = false) :
    (s.take (j + 1)).map asciiLower = (s.take p).map asciiLower ++ (s.drop p).take (j + 1 - p) := by
  have h' : (s.drop p)[j - p]? = some c := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' hp]; exact h
  rw [take_succ_of h, List.map_append, H, Nat.succ_sub hp, take_succ_of h', List.map_singleton,
    low_of_not hc, List.append_assoc]

end strings.ToLower

open strings.ToLower in
theorem strings.ToLower.wp_proof
    (wp_Grow : strings.Builder.Grow.spec (GF := GF) (hG := hG))
    (wp_String : strings.Builder.String.spec (GF := GF) (hG := hG))
    (wp_WriteByte : strings.Builder.WriteByte.spec (GF := GF) (hG := hG))
    (wp_WriteString : strings.Builder.WriteString.spec (GF := GF) (hG := hG))
    (wp_Map : strings.Map.spec (GF := GF) (hG := hG))
    (wp_unicode_ToLower : unicode.ToLower.spec (GF := GF) (hG := hG)) :
    strings.ToLower.spec (GF := GF) (hG := hG) := by
  intro s
  wp_start as #Hpkg
  wp_auto
  ihave HI : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 (j : Int) ∗
      "hasUpper" ∷ hasUpper_ptr ↦ (s.take j).any isUpper ∗
      "%Hj" ∷ ⌜j ≤ s.length ∧ ∀ c ∈ s.take j, c.toNat < 128⌝ : IProp GF)
    $$ [i hasUpper]
  · iexists 0
    iframe
    ipureintro; exact ⟨Nat.zero_le _, by simp⟩
  -- `isASCII` stays true, or the loop stops
  wp_for HI
  obtain ⟨Hj, Hasc⟩ := Hj
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hl
  have hlen : s.length < 2 ^ 61 := by
    have hm : maxAddr = 2 ^ 47 := rfl
    omega
  wp_if_destruct
  · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have Hlt : j < s.length := by revert Hif; word
    have Hk : sint.nat (W64 (j : Int)) = j := by word
    have Hk0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    obtain ⟨c, Hc⟩ : ∃ c, s[j]? = some c := ⟨_, List.getElem?_eq_getElem Hlt⟩
    try wp_auto
    simp only [Hk, Hk0, ↓reduceIte, Hc]
    have hu : uint.Z c = c.toNat := rfl
    by_cases hca : 128 ≤ c.toNat
    · -- not ASCII: `Map(unicode.ToLower, s)`
      wp_auto
      rw [_root_.decide_eq_true (by rw [show uint.Z (W8 128) = 128 from rfl, hu]; omega : uint.Z (W8 128) ≤ uint.Z c)]
      wp_auto
      wp_for_post
      wp_apply wp_Map s (functions unicode.ToLower []) unicode.toLower iprop(True) unicode.toLower_nonneg $$ []
      · isplitl []
        rotate_left
        · itrivial
        imodintro
        iintro %r
        imodintro
        iintro %Ψ - HΨ
        wp_apply wp_unicode_ToLower
        iapply HΨ
        itrivial
      iapply HΦ
      itrivial
    have h128 : ¬ uint.Z (W8 128) ≤ uint.Z c := by
      rw [show uint.Z (W8 128) = 128 from rfl, hu]; omega
    have hA : uint.Z (W8 65) ≤ uint.Z c ↔ 65 ≤ c.toNat := by
      rw [show uint.Z (W8 65) = 65 from rfl, hu]; omega
    have hZ : uint.Z c ≤ uint.Z (W8 90) ↔ c.toNat ≤ 90 := by
      rw [show uint.Z (W8 90) = 90 from rfl, hu]; omega
    wp_auto
    rw [_root_.decide_eq_false h128]
    wp_auto
    have hany : (s.take (j + 1)).any isUpper = ((s.take j).any isUpper || isUpper c) := by
      rw [take_succ_of Hc, List.any_append]; simp
    wp_join (v := #((s.take (j + 1)).any isUpper)) at (if: _ then #true else _)
      with [hasUpper c] as ⟨hasUpper, c⟩
    · cases hb : (s.take j).any isUpper <;> rw [hb] at hany
      · wp_auto
        by_cases h1 : 65 ≤ c.toNat
        · rw [_root_.decide_eq_true (hA.2 h1)]
          wp_auto
          rw [hany, Bool.false_or, isUpper,
            show decide (uint.Z c ≤ uint.Z (W8 90)) = decide (65 ≤ c.toNat ∧ c.toNat ≤ 90) from
              decide_eq_decide.2 (hZ.trans ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩)]
          iframe
          itrivial
        · rw [_root_.decide_eq_false (fun h => h1 (hA.1 h))]
          wp_auto
          rw [hany, Bool.false_or, isUpper, _root_.decide_eq_false (fun h => h1 h.1)]
          iframe
          itrivial
      · wp_auto
        rw [hany, Bool.true_or]
        iframe
        itrivial
    wp_for_post
    iframe
    iexists (j + 1)
    rw [show W64 (((j + 1 : Nat) : Int)) = W64 (j : Int) + W64 1 by word]
    iframe
    ipureintro
    refine ⟨Hlt, fun d hd => ?_⟩
    rw [take_succ_of Hc] at hd
    rcases List.mem_append.1 hd with hd | hd
    · exact Hasc d hd
    · rw [List.mem_singleton.1 hd]; omega
  simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
  have Hje : j = s.length := by revert Hif; word
  subst Hje
  rw [List.take_length] at Hasc ⊢
  rw [strings.toLower_ascii s Hasc]
  try simp only [Hif, decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  cases hl : s.any isUpper
  · wp_auto
    rw [map_low_of_not s hl]
    iapply HΦ
    itrivial
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hl
  have hlen : s.length < 2 ^ 61 := by
    have hm : maxAddr = 2 ^ 47 := rfl
    omega
  ihave Hb := strings.ownBuilder_zero b_ptr $$ b
  wp_apply wp_Grow b_ptr [] _ $$ [Hb] as Hb
  · iframe; ipureintro
    rw [List.length_nil]; word
  ihave HI : (∃ (j p : Nat), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "pos" ∷ pos_ptr ↦ W64 (p : Int) ∗
      "Hb" ∷ strings.ownBuilder b_ptr ((s.take p).map asciiLower) ∗
      "%Hj" ∷ ⌜p ≤ j ∧ j ≤ s.length ∧
        (s.take j).map asciiLower = (s.take p).map asciiLower ++ (s.drop p).take (j - p)⌝ : IProp GF)
    $$ [i pos Hb]
  · iexists 0, 0
    iframe
    ipureintro
    exact ⟨Nat.le_refl _, Nat.zero_le _, rfl⟩
  wp_for HI
  obtain ⟨Hpj, Hj', Hm⟩ := Hj
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hl
  have hlen : s.length < 2 ^ 61 := by
    have hm : maxAddr = 2 ^ 47 := rfl
    omega
  wp_if_destruct
  · simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    have Hlt : j < s.length := by revert Hif; word
    have Hk : sint.nat (W64 (j : Int)) = j := by word
    have Hk0 : 0 ≤ sint.Z (W64 (j : Int)) := by word
    obtain ⟨c, Hc⟩ : ∃ c, s[j]? = some c := ⟨_, List.getElem?_eq_getElem Hlt⟩
    try wp_auto
    simp only [Hk, Hk0, ↓reduceIte, Hc]
    wp_auto
    have hu : uint.Z c = c.toNat := rfl
    have hA : uint.Z (W8 65) ≤ uint.Z c ↔ 65 ≤ c.toNat := by
      rw [show uint.Z (W8 65) = 65 from rfl, hu]; omega
    have hZ : uint.Z c ≤ uint.Z (W8 90) ↔ c.toNat ≤ 90 := by
      rw [show uint.Z (W8 90) = 90 from rfl, hu]; omega
    wp_bind (if: _ then _ else #false)
    ihave Hc : iprop(WP (if: #(decide (uint.Z (W8 65) ≤ uint.Z c)) then
        ![go.byte] #c_ptr ≤⟨go.byte⟩ #(W8 90) else #false)
      {{ v, ⌜v = #(isUpper c)⌝ ∗ c_ptr ↦ c }}) $$ [c]
    · by_cases h1 : 65 ≤ c.toNat
      · rw [_root_.decide_eq_true (hA.2 h1)]
        wp_auto
        rw [isUpper, show decide (uint.Z c ≤ uint.Z (W8 90)) = decide (65 ≤ c.toNat ∧ c.toNat ≤ 90)
          from decide_eq_decide.2 (hZ.trans ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩)]
        iframe
        itrivial
      · rw [_root_.decide_eq_false (fun h => h1 (hA.1 h))]
        wp_auto
        rw [isUpper, _root_.decide_eq_false (fun h => h1 h.1)]
        iframe
        itrivial
    iapply wp_wand $$ Hc
    iintro %v ⟨%hv, c⟩
    subst hv
    wp_auto
    cases hlc : isUpper c
    · -- not a letter in lower case: the run `s[pos:i]` grows
      wp_auto
      wp_for_post
      iframe
      iexists (j + 1), p
      rw [show W64 (((j + 1 : Nat) : Int)) = W64 (j : Int) + W64 1 by word]
      iframe
      ipureintro
      exact ⟨by omega, Hlt, step Hc Hpj Hm hlc⟩
    · wp_auto
      wp_join iprop("s" ∷ s_ptr ↦ s ∗ "pos" ∷ pos_ptr ↦ W64 (p : Int) ∗
          "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "Hb" ∷ strings.ownBuilder b_ptr ((s.take j).map asciiLower))
        at (if: _ then _ else _) with [s pos i Hb] as ⟨s, pos, i, Hb⟩
      · wp_if_destruct
        · have hs : sint.nat (W64 (j : Int)) = j := by word
          have hp : sint.nat (W64 (p : Int)) = p := by word
          rw [ite_eq_left (by word), hs, hp]
          wp_apply wp_WriteString $$ [$Hb] as Hb
          rw [← Hm]
          iframe
          itrivial
        · have : p = j := by revert Hif; word
          subst this
          iframe
      wp_apply wp_WriteByte $$ [$Hb] as Hb
      wp_for_post
      iframe
      iexists (j + 1), (j + 1)
      rw [show W64 (((j + 1 : Nat) : Int)) = W64 (j : Int) + W64 1 by word,
        show (s.take (j + 1)).map asciiLower = (s.take j).map asciiLower ++ [c + 32] by
          rw [take_succ_of Hc, List.map_append, List.map_singleton, low_of_upper hlc]]
      iframe
      ipureintro
      exact ⟨Nat.le_refl _, Hlt, by simp⟩
  simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
  have Hje : j = s.length := by revert Hif; word
  subst Hje
  simp only [Int.lt_irrefl, _root_.decide_false, Bool.false_eq_true, ↓reduceIte]
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hl
  have hlen : s.length < 2 ^ 61 := by
    have hm : maxAddr = 2 ^ 47 := rfl
    omega
  wp_if_destruct
  · have hs : sint.nat (W64 (s.length : Int)) = s.length := by word
    have hp : sint.nat (W64 (p : Int)) = p := by word
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len_maxAddr as %hl
    have hlen : s.length < 2 ^ 61 := by
      have hm : maxAddr = 2 ^ 47 := rfl
      omega
    rw [ite_eq_left (by word), hs, hp]
    wp_apply wp_WriteString $$ [$Hb] as Hb
    rw [← Hm, List.take_length]
    wp_apply wp_String $$ [$Hb] as Hb
    iapply HΦ
    itrivial
  · have : p = s.length := by revert Hif; word
    subst this
    rw [List.take_length]
    wp_apply wp_String $$ [$Hb] as Hb
    iapply HΦ
    itrivial

end proof

end Perennial
