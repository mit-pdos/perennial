/-
The proof of `bytes.ToLower`.
-/
module

public import Perennial.Spec.bytes.ToLower
public import Perennial.Spec.bytes.Map
public import Perennial.Spec.unicode.ToLower
public import Perennial.Spec.internal.bytealg.MakeNoZero

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

/-- `c` is a letter `A` to `Z`. -/
private def bytes.ToLower.isUpper (c : w8) : Bool := decide (65 ≤ c.toNat ∧ c.toNat ≤ 90)

namespace bytes.ToLower

private theorem low_of_not {c : w8} (h : isUpper c = false) : strings.asciiLower c = c := by
  simp only [isUpper, decide_eq_false_iff_not] at h
  rw [strings.asciiLower, ite_eq_right h]

private theorem low_of_upper {c : w8} (h : isUpper c = true) : strings.asciiLower c = c + 32 := by
  simp only [isUpper, decide_eq_true_eq] at h
  rw [strings.asciiLower, ite_eq_left h]

private theorem map_low_of_not (s : GoString) (h : s.any isUpper = false) : s.map strings.asciiLower = s :=
  (List.map_congr_left fun c hc =>
    low_of_not (by simpa using List.any_eq_false.1 h c hc)).trans (List.map_id s)

private theorem take_succ_of {s : List w8} {j : Nat} {c : w8} (h : s[j]? = some c) :
    s.take (j + 1) = s.take j ++ [c] := by
  rw [List.take_add_one, h]; rfl

end bytes.ToLower

/-- A slice with its capacity cut to its length (`s[:n:n]`) holds the same elements. -/
private theorem ownSlice_clip (s : GoSlice) (vs : List w8) :
    (s ↦* vs : IProp GF) ⊢ slice.mk s.ptr s.len s.len ↦* vs := by
  rw [ownSlice_unseal]; unfold ownSliceDef
  iintro (%H | ⟨Hsl, -⟩)
  · ileft; ipureintro
    obtain ⟨rfl, rfl⟩ := H
    exact ⟨rfl, rfl⟩
  · iright
    iframe Hsl
    ipureintro; exact Int.le_refl _

set_option hygiene false in
/-- `c := s[i]`, the byte `c` at `j`, and the comparisons of `'A' <= c && c <= 'Z'`. -/
local macro "lower_load" : tactic => `(tactic| (
  have Hlt : j < bs.length := by word
  obtain ⟨c, Hc⟩ : ∃ c, bs[j]? = some c := ⟨_, List.getElem?_eq_getElem Hlt⟩
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z s.len from ⟨by word, by word⟩)]
  wp_apply wp_load_slice_index s (sint.Z (W64 (j : Int))) bs dq c (by word) $$ [Hs] as Hs
  · iframe Hs; ipureintro
    rw [show (sint.Z (W64 (j : Int))).toNat = j by word]; exact Hc
  try wp_auto
  have hu : uint.Z c = c.toNat := rfl
  have hA : uint.Z (W8 65) ≤ uint.Z c ↔ 65 ≤ c.toNat := by
    rw [show uint.Z (W8 65) = 65 from rfl, hu]; omega
  have hZ : uint.Z c ≤ uint.Z (W8 90) ↔ c.toNat ≤ 90 := by
    rw [show uint.Z (W8 90) = 90 from rfl, hu]; omega))

open bytes.ToLower in
theorem bytes.ToLower.wp_proof
    (wp_Map : bytes.Map.spec (GF := GF) (hG := hG))
    (wp_unicode_ToLower : unicode.ToLower.spec (GF := GF) (hG := hG))
    (wp_MakeNoZero : internal.bytealg.MakeNoZero.spec (GF := GF) (hG := hG)) :
    bytes.ToLower.spec (GF := GF) (hG := hG) := by
  intro s bs dq
  wp_start as Hs
  ihave %Hlen := ownSlice_len $$ Hs
  ihave #Hu : isPkgInit (PROP := IProp GF) pkg_id.unicode $$ []
  · iPkgInit
  wp_auto
  ihave HI : (∃ (j : Nat), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "Hs" ∷ s ↦*{dq} bs ∗
      "hasUpper" ∷ hasUpper_ptr ↦ (bs.take j).any isUpper ∗
      "%Hj" ∷ ⌜j ≤ bs.length ∧ ∀ c ∈ bs.take j, c.toNat < 128⌝ : IProp GF)
    $$ [i hasUpper Hs]
  · iexists 0
    iframe
    ipureintro; exact ⟨Nat.zero_le _, by simp⟩
  -- `isASCII` stays true, or the loop stops
  wp_for HI
  obtain ⟨Hj, Hasc⟩ := Hj
  wp_if_destruct
  · lower_load
    by_cases hca : 128 ≤ c.toNat
    · -- not ASCII: `Map(unicode.ToLower, s)`
      rw [_root_.decide_eq_true (by rw [show uint.Z (W8 128) = 128 from rfl, hu]; omega : uint.Z (W8 128) ≤ uint.Z c)]
      wp_auto
      wp_for_post
      wp_apply wp_Map s bs dq (functions unicode.ToLower []) unicode.toLower iprop(True) unicode.toLower_nonneg $$ [Hs]
        as %s' ⟨Hs, Hs', Hcap, -⟩
      · iframe Hs
        isplitl []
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
      iframe
    have h128 : ¬ uint.Z (W8 128) ≤ uint.Z c := by
      rw [show uint.Z (W8 128) = 128 from rfl, hu]; omega
    rw [_root_.decide_eq_false h128]
    wp_auto
    have hany : (bs.take (j + 1)).any isUpper = ((bs.take j).any isUpper || isUpper c) := by
      rw [take_succ_of Hc, List.any_append]; simp
    wp_join (v := #((bs.take (j + 1)).any isUpper)) at (if: _ then #true else _)
      with [hasUpper c] as ⟨hasUpper, c⟩
    · cases hb : (bs.take j).any isUpper <;> rw [hb] at hany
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
  have Hje : j = bs.length := by word
  subst Hje
  rw [List.take_length] at Hasc ⊢
  rw [strings.toLower_ascii bs Hasc]
  try wp_auto
  cases hl : bs.any isUpper
  · -- no letter to change: a copy
    wp_auto
    rw [map_low_of_not bs hl]
    wp_apply wp_string_to_bytes as %e ⟨He, Hecap⟩
    wp_apply wp_slice_append (V := w8) e [] s bs dq $$ [$He $Hecap $Hs] as %s' ⟨Hs', Hcap, Hs⟩
    iapply HΦ
    rw [List.nil_append]
    iframe
  wp_auto
  wp_apply wp_MakeNoZero s.len as %nb %ys ⟨Hnb, -, %Hys⟩
  · ipureintro; word
  ihave %Hnbl := ownSlice_len $$ Hnb
  ihave %Hnbw := ownSlice_wf $$ Hnb
  have hnl : nb.len = s.len := by word
  have hnz : sint.Z nb.len = sint.Z s.len := by rw [hnl]
  rw [ite_eq_left (by simp only [show sint.Z (W64 0) = 0 from rfl]; omega)]
  -- `b`, the whole of the new slice, with no capacity left
  ihave Hb := ownSlice_clip nb ys $$ Hnb
  obtain ⟨b, hb⟩ : ∃ b : GoSlice, slice.fullSlice nb w8 (W64 0) s.len s.len = b ∧ slice.mk nb.ptr nb.len nb.len = b ∧
      b.len = s.len ∧ b.cap = s.len := by
    refine ⟨slice.mk nb.ptr nb.len nb.len, ?_, rfl, hnl, hnl⟩
    simp only [slice.fullSlice, sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0, hnl]
    congr 1 <;> word
  rw [hb.2.1]
  rw [hb.1]
  ihave Hcap := ownSliceCap_empty (V := w8) (GF := GF) b (by rw [hb.2.2.1, hb.2.2.2]) (by rw [hb.2.2.1]; word)
  try wp_auto
  ihave HI : (∃ (j : Nat) (zs : List w8), "i" ∷ i_ptr ↦ W64 (j : Int) ∗ "Hs" ∷ s ↦*{dq} bs ∗ "Hb" ∷ b ↦* zs ∗
      "%Hj" ∷ ⌜j ≤ bs.length ∧ zs.length = bs.length ∧ zs.take j = (bs.take j).map strings.asciiLower⌝ : IProp GF)
    $$ [i Hs Hb]
  · iexists 0, ys
    iframe
    ipureintro
    exact ⟨Nat.zero_le _, by rw [Hys, Hlen.1], rfl⟩
  wp_for HI
  obtain ⟨Hj, Hzl, Hz⟩ := Hj
  wp_if_destruct
  · try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
    lower_load
    wp_bind (if: _ then _ else #false)
    ihave Hw : iprop(WP (if: #(decide (uint.Z (W8 65) ≤ uint.Z c)) then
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
    iapply wp_wand $$ Hw
    iintro %v ⟨%hv, c⟩
    subst hv
    wp_auto
    wp_join iprop(c_ptr ↦ strings.asciiLower c ∗ b_ptr ↦ b ∗ i_ptr ↦ W64 (j : Int)) at (if: _ then _ else _)
      with [c b i] as ⟨c, b, i⟩
    · cases hlc : isUpper c
      · wp_auto
        rw [low_of_not hlc]
        iframe
        itrivial
      · wp_auto
        rw [low_of_upper hlc]
        iframe
        itrivial
    try wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 (j : Int)) ∧ sint.Z (W64 (j : Int)) < sint.Z b.len from
      ⟨by word, by rw [hb.2.2.1]; word⟩)]
    try wp_auto
    wp_apply wp_store_slice_index b (sint.Z (W64 (j : Int))) zs (strings.asciiLower c) $$ [Hb] as Hb
    · iframe Hb; ipureintro; constructor <;> word
    wp_for_post
    iframe
    iexists (j + 1), _
    rw [show W64 (((j + 1 : Nat) : Int)) = W64 (j : Int) + W64 1 by word]
    iframe
    ipureintro
    rw [show (sint.Z (W64 (j : Int))).toNat = j by word]
    refine ⟨Hlt, by rw [List.length_set, Hzl], ?_⟩
    rw [take_succ_of (c := strings.asciiLower c) (by rw [List.getElem?_set_self (by omega)]), List.take_set_of_le (Nat.le_refl _), Hz,
      take_succ_of Hc, List.map_append, List.map_singleton]
  try simp only [intoVal_eq_iff, decide_eq_true_eq] at Hif
  have Hje : j = bs.length := by word
  subst Hje
  rw [List.take_length, ← Hzl, List.take_length] at Hz
  subst Hz
  try wp_auto
  iapply HΦ
  iframe
  iexact Hcap

end proof

end Perennial
