/-
The proof of `strings.Replace`.
-/
module

public import Perennial.Spec.strings.Replace
public import Perennial.Spec.strings.Count
public import Perennial.Spec.strings.Index
public import Perennial.Spec.strings.Builder__Grow
public import Perennial.Spec.strings.Builder__String
public import Perennial.Spec.strings.Builder__WriteString
public import Perennial.Proof.strings.BuilderBasics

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

theorem strings.Replace.wp_proof
    (wp_Count : strings.Count.spec (GF := GF) (hG := hG))
    (wp_Index : strings.Index.spec (GF := GF) (hG := hG))
    (wp_Grow : strings.Builder.Grow.spec (GF := GF) (hG := hG))
    (wp_String : strings.Builder.String.spec (GF := GF) (hG := hG))
    (wp_WriteString : strings.Builder.WriteString.spec (GF := GF) (hG := hG)) :
    strings.Replace.spec (GF := GF) (hG := hG) := by
  intro s old new n hold hsl hlen
  generalize hk : (if sint.Z n < 0 then strings.countOcc s old else sint.nat n) = k at hlen ⊢
  have holdl : 0 < old.length := List.length_pos_iff.2 hold
  wp_start as #Hinit
  wp_auto
  -- `if old == new || n == 0 { return s }`
  by_cases hon : old = new
  · subst hon
    rw [_root_.decide_eq_true rfl, strings.replaceN_self]
    wp_auto
    iapply HΦ
    itrivial
  rw [_root_.decide_eq_false hon]
  wp_auto
  wp_if_destruct
  · rw [← hk, ite_eq_right (by decide), show sint.nat (W64 0) = 0 from rfl, strings.replaceN_zero]
    iapply HΦ
    itrivial
  have hcount : strings.count s old = strings.countOcc s old := by
    rw [strings.count, ite_eq_right hold]
  have hmle : strings.countOcc s old * old.length ≤ s.length := by
    have := strings.replaceN_length old [] hold _ s (Nat.le_refl _)
    simp only [List.length_nil, Nat.mul_zero] at this
    omega
  have hmle' : strings.countOcc s old ≤ s.length :=
    Nat.le_trans (Nat.le_mul_of_pos_right _ holdl) hmle
  wp_apply wp_Count
  rw [hcount]
  have hm : strings.countOcc s old < 2 ^ 63 := by omega
  by_cases hm0 : strings.countOcc s old = 0
  · rw [hm0, _root_.decide_eq_true (show W64 ((0 : Nat) : Int) = W64 0 from rfl)]
    wp_auto
    rw [strings.replaceN_countOcc_le _ _ hold k s (by omega), hm0, strings.replaceN_zero]
    iapply HΦ
    itrivial
  rw [_root_.decide_eq_false (show ¬ W64 (strings.countOcc s old : Int) = W64 0 by word)]
  wp_auto
  -- `K`, the number of replacements
  have hnn : 0 ≤ sint.Z n → ((sint.nat n : Nat) : Int) = sint.Z n := Int.toNat_of_nonneg
  obtain ⟨K, hK, hKm, hKn⟩ : ∃ K, strings.replaceN old new k s = strings.replaceN old new K s ∧
      K ≤ strings.countOcc s old ∧
      (if sint.Z n < 0 ∨ (strings.countOcc s old : Int) < sint.Z n then
        W64 (strings.countOcc s old : Int) else n) = W64 (K : Int) := by
    by_cases h : sint.Z n < 0 ∨ (strings.countOcc s old : Int) < sint.Z n
    · refine ⟨_, strings.replaceN_countOcc_le _ _ hold k s ?_, Nat.le_refl _, ite_eq_left h⟩
      rw [← hk]; split <;> omega
    · refine ⟨k, rfl, ?_, ?_⟩
      · rw [← hk, ite_eq_right (by omega)]; omega
      · rw [ite_eq_right h, ← hk, ite_eq_right (by omega)]; word
  rw [hK] at hlen ⊢
  have hms : sint.Z (W64 (strings.countOcc s old : Int)) = strings.countOcc s old := by word
  wp_join iprop("n" ∷ n_ptr ↦ W64 (K : Int) ∗ "m" ∷ m_ptr ↦ W64 (strings.countOcc s old : Int))
    at (if: _ then _ else _) with [n m] as ⟨n, m⟩
  · by_cases hneg : sint.Z n < 0
    · rw [_root_.decide_eq_true (show sint.Z n < sint.Z (W64 0) from hneg)]
      rw [ite_eq_left (.inl hneg)] at hKn
      wp_auto
      rw [← hKn]
      iframe
      itrivial
    · rw [_root_.decide_eq_false (show ¬ sint.Z n < sint.Z (W64 0) from hneg)]
      wp_auto
      by_cases hlt : (strings.countOcc s old : Int) < sint.Z n
      · rw [_root_.decide_eq_true (by rw [hms]; exact hlt)]
        rw [ite_eq_left (.inr hlt)] at hKn
        wp_auto
        rw [← hKn]
        iframe
        itrivial
      · rw [_root_.decide_eq_false (by rw [hms]; exact hlt)]
        rw [ite_eq_right (by omega)] at hKn
        wp_auto
        rw [← hKn]
        iframe
        itrivial
  have hlenK := strings.replaceN_length old new hold K s hKm
  generalize hr : strings.replaceN old new K s = r at hlen hlenK ⊢
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
  have hgrow : W64 (s.length : Int) + W64 (K : Int) * (W64 (new.length : Int) - W64 (old.length : Int)) =
      W64 (r.length : Int) := by
    have e : (r.length : Int) = s.length + K * ((new.length : Int) - old.length) := by
      rw [Int.mul_sub]; have := congrArg (Nat.cast (R := Int)) hlenK; push_cast at this; omega
    rw [e, show W64 (new.length : Int) - W64 (old.length : Int) =
      W64 ((new.length : Int) - old.length) by word]
    simp only [BitVec.ofInt_add, BitVec.ofInt_mul]
  rw [hgrow]
  ihave Hb := strings.ownBuilder_zero b_ptr $$ b
  wp_apply wp_Grow b_ptr [] _ $$ [Hb] as Hb
  · iframe; ipureintro; simp; word
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hol
  rw [_root_.decide_eq_true (show sint.Z (W64 0) < sint.Z (W64 (old.length : Int)) by word)]
  wp_auto
  ihave HI : (∃ (i p : Nat) (out : GoString), "ri" ∷ «$range_i_ptr» ↦ W64 (i : Int) ∗
      "start" ∷ start_ptr ↦ W64 (p : Int) ∗ "Hb" ∷ strings.ownBuilder b_ptr out ∗
      "%Hi" ∷ ⌜i ≤ K ∧ p ≤ s.length ∧ K - i ≤ strings.countOcc (s.drop p) old ∧
        out ++ strings.replaceN old new (K - i) (s.drop p) = r⌝ : IProp GF)
    $$ [«$range_i» start Hb]
  · iexists 0, 0, []
    iframe
    ipureintro
    exact ⟨Nat.zero_le _, Nat.zero_le _, hKm, hr⟩
  wp_for HI
  obtain ⟨HiK, Hp, Hc, Ho⟩ := Hi
  have hKb : K < 2 ^ 63 := by omega
  by_cases hiK : i < K
  · rw [_root_.decide_eq_true (show sint.Z (W64 (i : Int)) < sint.Z (W64 (K : Int)) by word)]
    simp only [↓reduceIte]
    wp_auto
    have hps : sint.nat (W64 (p : Int)) = p := by word
    have hss : sint.nat (W64 (s.length : Int)) = s.length := by word
    have hdl : (s.drop p).length = s.length - p := List.length_drop
    have htk : List.take (s.length - p) (s.drop p) = s.drop p :=
      List.take_of_length_le (Nat.le_of_eq hdl)
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    rw [ite_eq_left (by word), hss, hps, htk]
    wp_auto
    wp_apply wp_Index as %-
    -- there is an instance left
    have hf : 0 ≤ internal.bytealg.index (s.drop p) old := by
      refine Classical.byContradiction fun h => ?_
      rw [strings.countOcc_not_found _ _ h] at Hc; omega
    have hb := (internal.bytealg.index_bounds (s.drop p) old).2 hf
    obtain ⟨K', hK'⟩ : ∃ K', K - i = K' + 1 := ⟨K - i - 1, by omega⟩
    rw [hK'] at Ho Hc
    rw [strings.countOcc_found _ _ hold hf] at Hc
    rw [strings.replaceN_found _ _ _ _ hf] at Ho
    obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le hf
    rw [hq] at hb Hc Ho ⊢
    rw [Int.toNat_natCast, List.drop_drop] at Hc Ho
    rw [hdl] at hb
    rw [show W64 (p : Int) + W64 (q : Int) = W64 ((p + q : Nat) : Int) by word]
    have hpq : sint.nat (W64 ((p + q : Nat) : Int)) = p + q := by word
    try wp_auto
    rw [ite_eq_left (by word), hpq, hps, Nat.add_sub_cancel_left]
    wp_apply wp_WriteString $$ [$Hb] as Hb
    wp_apply wp_WriteString $$ [$Hb] as Hb
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    wp_for_post
    iframe
    iexists (i + 1), (p + (q + old.length)), _
    rw [show W64 (((i + 1 : Nat) : Int)) = W64 (i : Int) + W64 1 by word,
      show W64 (((p + (q + old.length) : Nat) : Int)) =
        W64 ((p + q : Nat) : Int) + W64 (old.length : Int) by word]
    iframe
    ipureintro
    rw [show K - (i + 1) = K' by omega]
    exact ⟨hiK, by omega, Nat.le_of_succ_le_succ Hc, by rw [← Ho]; simp only [List.append_assoc]⟩
  · rw [_root_.decide_eq_false (show ¬ sint.Z (W64 (i : Int)) < sint.Z (W64 (K : Int)) by word)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hps : sint.nat (W64 (p : Int)) = p := by word
    have hss : sint.nat (W64 (s.length : Int)) = s.length := by word
    have htk : List.take (s.length - p) (s.drop p) = s.drop p :=
      List.take_of_length_le (Nat.le_of_eq List.length_drop)
    rw [show K - i = 0 by omega, strings.replaceN_zero] at Ho
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %-
    rw [ite_eq_left (by word), hss, hps, htk]
    wp_apply wp_WriteString $$ [$Hb] as Hb
    rw [Ho]
    wp_apply wp_String $$ [$Hb] as Hb
    iapply HΦ
    itrivial

end proof

end Perennial
