/-
The proof of `math/big.stack.nat`.
-/
module

public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.slices.Grow
public import Perennial.Proof.math.big.Scratch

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

theorem math.big.stack.nat.wp_proof
    (wp_Grow : slices.Grow.spec (GF := GF) (hG := hG)) :
    math.big.stack.nat.spec (GF := GF) (hG := hG) := fun p s ws n hn hb => by
  wp_start as ⟨Hp, Hs⟩
  iunfold stackTop at Hp
  icases Hp with ⟨Hp, Hc⟩
  ihave %hw := ownSlice_len $$ Hs
  wp_auto
  let nr := (n + W64 3) &&& ~~~W64 3
  have hnr : sint.Z n ≤ sint.Z nr ∧ sint.Z nr ≤ sint.Z n + 3 := round_stack n hn hb
  wp_apply wp_Grow s ws nr $$ [Hs Hc] as %g ⟨Hg, Hgc, %hg, %hfit, Hkeep⟩
  · iframe; ipureintro; omega
  ihave Hkeep : (⌜g = s⌝ ∨ s ↦* ws : IProp GF) $$ [Hkeep]
  · by_cases h : sint.Z nr ≤ sint.Z s.cap - sint.Z s.len
    · ileft; ipureintro; exact hfit h
    rw [ite_eq_right h]
    icases Hkeep with ⟨Hs, -⟩
    iright; iexact Hs
  ihave %lg := ownSlice_len $$ Hg
  have ho : 0 ≤ sint.Z s.len := hw.2
  have hl : g.len = s.len := by word
  let m := s.len + nr
  have hm : sint.Z m = sint.Z s.len + sint.Z nr := by unfold m; word
  have hmc : sint.Z m ≤ sint.Z g.cap := by rw [hl] at hg; omega
  rw [ite_eq_left (by word)]
  wp_auto
  icases ownSlice_slice_into_capacity (W64 0) m g ws $$ [Hg Hgc] with ⟨%extra, -, Hg, Hgc⟩
  · iframe; ipureintro; rw [hl]; word
  let b := slice.slice g w64 (W64 0) m
  let k := s.len + n
  have hbl : b.len = m := (slice_prefix_len _ _).1
  have hbc : b.cap = g.cap := (slice_prefix_len _ _).2
  have hk : sint.Z k = sint.Z s.len + sint.Z n := by unfold k; word
  have bounds : 0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z k ∧ sint.Z k ≤ sint.Z b.len := by
    rw [hbl]; omega
  rw [ite_eq_left (by word)]
  wp_auto
  let r := slice.fullSlice b w64 s.len k k
  have hr : r.len = n := by change k - s.len = n; unfold k; word
  have hc : r.cap = n := hr
  icases (ownSlice_slice s.len k b _ _ bounds).1 $$ Hg with ⟨Hlo, Hmid, Hhi⟩
  icases limit_capacity (slice.slice b w64 s.len k) r _ rfl rfl rfl $$ Hmid with ⟨Hr, Hback⟩
  ihave %lr := ownSlice_len $$ Hr
  have hpre : slice.slice b w64 (W64 0) s.len = g := by
    unfold b
    rw [slice_slice_zero _ _ _ _ (by decide), ← hl, ← slice_slice_trivial (V := w64)]
  ihave Hret : (stackTop p b ∗ s ↦* ws ∗ stackExtra s b r : IProp GF)
      $$ [Hp Hlo Hhi Hgc Hback Hkeep]
  · unfold stackTop stackExtra
    iframe Hp Hgc
    icases Hkeep with (%he | Hs)
    · ihave Hlo : (s ↦* ws : IProp GF) $$ [Hlo]
      · rw [hpre, he, show sint.nat (W64 0) = 0 from rfl, List.drop_zero, ← hw.1, List.take_left]; iframe
      iframe Hlo
      iexists k, _
      iframe Hhi Hback
      isplitr
      · ipureintro; exact ⟨bounds.1, bounds.2.1, bounds.2.2, rfl⟩
      ileft; ipureintro; exact hpre.trans (he)
    iframe Hs
    iexists k, _
    iframe Hhi Hback
    isplitr
    · ipureintro; exact ⟨bounds.1, bounds.2.1, bounds.2.2, rfl⟩
    iright; iexists _; iframe
  wp_if_destruct
  · rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index r (sint.Z (W64 0)) _ (W64 0xfedcb) $$ [Hr] as Hr
    · iframe; ipureintro; rw [lr.1, hr]; word
    wp_auto
    iapply HΦ
    iexists _, b
    iframe Hr Hret
    isplitr
    · iapply ownSliceCap_empty r rfl (by rw [hr]; omega)
    ipureintro
    exact ⟨hr, hc, ho, by word, by word⟩
  iapply HΦ
  iexists _, b
  iframe Hr Hret
  isplitr
  · iapply ownSliceCap_empty r rfl (by rw [hr]; omega)
  ipureintro
  exact ⟨hr, hc, ho, by word, by word⟩

end proof

end Perennial
