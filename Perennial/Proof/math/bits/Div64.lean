/-
The proof of `math.bits.Div64`.
-/
module

public import Perennial.Spec.math.bits.Div64
public import Perennial.Spec.math.bits.LeadingZeros64
public import Perennial.Proof.math.bits.Division

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

set_option maxRecDepth 4096 in
theorem math.bits.Div64.wp_proof
    (wp_LeadingZeros64 : math.bits.LeadingZeros64.spec (GF := GF) (hG := hG)) :
    math.bits.Div64.spec (GF := GF) (hG := hG) := fun hi lo y hy => by
  wp_start
  wp_auto
  rw [decide_eq_false (show y ≠ W64 0 by word)]
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · rw [ite_eq_right (by word)]
    wp_auto
    rw [ite_eq_right (by word)]
    wp_auto
    iapply HΦ
    ipureintro
    rw [show uint.Z (W64 0) = 0 from rfl, Int.zero_mul, Int.zero_add]
    exact div_word lo y (by word)
  wp_apply wp_LeadingZeros64 y as %s %hs
  rcases hs with ⟨hz, -⟩ | hs
  · exfalso; word
  let u := hi <<< s ||| lo >>> (W64 64 - s)
  let d := y <<< s
  let w := lo <<< s
  let a := d >>> W64 32
  let b := d &&& W64 4294967295
  let v := w >>> W64 32
  have sc : Scaled hi lo y s u w d := scale_division hi lo y s hy hs
  have hv : uint.Z v < 2^32 := by
    obtain ⟨hw, hlow⟩ := split_halves w
    have : uint.Z w < 2^64 := by word
    have : 0 ≤ uint.Z (w &&& W64 4294967295) := by word
    unfold v; omega
  have h₁ : Digit u v d a b := sc.digit u v sc.fits hv
  rw [ite_eq_right (Int.ne_of_gt h₁.high)]
  wp_auto
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
    ∃ (q r : w64), q1_ptr ↦ q ∗ rhat_ptr ↦ r ∗ yn1_ptr ↦ a ∗ yn0_ptr ↦ b ∗ un1_ptr ↦ v ∗
      ⌜digitResult u v d q⌝))) $$ [q1 rhat yn1 yn0 un1]
  · ihave HI : (∃ (q r : w64), "q1" ∷ q1_ptr ↦ q ∗ "rhat" ∷ rhat_ptr ↦ r ∗
        "%he" ∷ ⌜estimate u v d a q r ∧ uint.Z r < 2^32⌝ : IProp GF) $$ [q1 rhat]
    · iexists (u / a), (u - u / a * a)
      iframe
      ipureintro; exact h₁.start
    wp_for HI
    wp_if_destruct
    focus
      have hstep := h₁.correct he.1 he.2 ((h₁.guard he.1 he.2).1 (.inl Hif))
    rotate_left
    focus
      have hq := Hif
      wp_if_destruct
      rotate_left
      · have hout := h₁.done he.1 (Int.le_of_not_gt (fun hgt =>
          ((h₁.guard he.1 he.2).2 hgt).elim hq Hif))
        isplitr
        · ipureintro; exact True.intro
        iexists q, r
        iframe
        ipureintro; exact hout
      have hstep := h₁.correct he.1 he.2 ((h₁.guard he.1 he.2).1 (.inr Hif))
    all_goals
      wp_if_destruct
      · wp_for_post
        isplitr
        · ipureintro; rfl
        iexists q - W64 1, r + a
        iframe
        ipureintro; exact h₁.stop hstep Hif
      wp_for_post
      iframe
      iexists q - W64 1, r + a
      iframe
      ipureintro; exact ⟨hstep, Int.lt_of_not_ge Hif⟩
  iintro %ret ⟨%hret, %q₁, %r₁, q1, rhat, yn1, yn0, un1, %hr₁⟩
  subst ret
  wp_auto
  let mid := u * W64 4294967296 + v - q₁ * d
  let v₀ := w &&& W64 4294967295
  have h₀ : Digit mid v₀ d a b := sc.digit mid v₀ hr₁.2.2 (split_halves w).2
  rw [ite_eq_right (Int.ne_of_gt h₀.high)]
  wp_auto
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
    ∃ (q r : w64), q0_ptr ↦ q ∗ rhat_ptr ↦ r ∗ yn1_ptr ↦ a ∗ yn0_ptr ↦ b ∗ un0_ptr ↦ v₀ ∗
      ⌜digitResult mid v₀ d q⌝))) $$ [q0 rhat yn1 yn0 un0]
  · ihave HI : (∃ (q r : w64), "q0" ∷ q0_ptr ↦ q ∗ "rhat" ∷ rhat_ptr ↦ r ∗
        "%he" ∷ ⌜estimate mid v₀ d a q r ∧ uint.Z r < 2^32⌝ : IProp GF) $$ [q0 rhat]
    · iexists (mid / a), (mid - mid / a * a)
      iframe
      ipureintro; exact h₀.start
    wp_for HI
    wp_if_destruct
    focus
      have hstep := h₀.correct he.1 he.2 ((h₀.guard he.1 he.2).1 (.inl Hif))
    rotate_left
    focus
      have hq := Hif
      wp_if_destruct
      rotate_left
      · have hout := h₀.done he.1 (Int.le_of_not_gt (fun hgt =>
          ((h₀.guard he.1 he.2).2 hgt).elim hq Hif))
        isplitr
        · ipureintro; exact True.intro
        iexists q, r
        iframe
        ipureintro; exact hout
      have hstep := h₀.correct he.1 he.2 ((h₀.guard he.1 he.2).1 (.inr Hif))
    all_goals
      wp_if_destruct
      · wp_for_post
        isplitr
        · ipureintro; rfl
        iexists q - W64 1, r + a
        iframe
        ipureintro; exact h₀.stop hstep Hif
      wp_for_post
      iframe
      iexists q - W64 1, r + a
      iframe
      ipureintro; exact ⟨hstep, Int.lt_of_not_ge Hif⟩
  iintro %ret ⟨%hret, %q₀, %r₀, q0, rhat, yn1, yn0, un0, %hr₀⟩
  subst ret
  wp_auto
  iapply HΦ
  ipureintro
  exact sc.finish q₁ q₀ hr₁ hr₀

end proof

end Perennial
