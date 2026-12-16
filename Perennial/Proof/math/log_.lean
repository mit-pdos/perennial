/-
The proof of `math.log`.
-/
module

public import Perennial.Spec.math.log_
public import Perennial.Spec.math.IsNaN
public import Perennial.Spec.math.IsInf
public import Perennial.Spec.math.NaN
public import Perennial.Spec.math.Inf
public import Perennial.Spec.math.Frexp
public import Perennial.Proof.math.LogBounds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
open math.LogEval
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

set_option maxHeartbeats 2500000 in
theorem math.log.wp_proof
    (wp_IsNaN : math.IsNaN.spec (GF := GF) (hG := hG))
    (wp_IsInf : math.IsInf.spec (GF := GF) (hG := hG))
    (wp_NaN : math.NaN.spec (GF := GF) (hG := hG))
    (wp_Inf : math.Inf.spec (GF := GF) (hG := hG))
    (wp_Frexp : math.Frexp.spec (GF := GF) (hG := hG)) :
    math.log.spec (GF := GF) (hG := hG) := by
  intro x
  wp_start
  by_cases hx : math.portableLogDomain x
  · obtain ⟨zero, inf, ninf, nan, _⟩ := normal hx
    wp_auto
    wp_apply wp_IsNaN
    rw [nan]; wp_auto
    wp_apply wp_IsInf as %b %hb
    rw [show b = false by simp [inf, ninf] at hb; exact hb]
    wp_auto
    rw [(guards hx).2.2]; wp_auto
    rw [zero]; wp_auto
    wp_apply wp_Frexp as %fr %ki %h
    have hf : fr = math.logFraction x := (h (normal hx)).1
    have hk : ki = math.logExponent x := (h (normal hx)).2
    subst fr ki
    generalize branch : (float64Leb (math.logFraction x) (W64 0x3fe6a09e667f3bcd) &&
      !float64Eq (math.logFraction x) (W64 0x3fe6a09e667f3bcd)) = test
    cases test
    case' false =>
      wp_auto
      obtain ⟨m, hd, le⟩ := fraction hx
      have hr : Reduced (math.logFraction x) := ⟨m, hd, Rat.le_trans le (by decide)⟩
      have bk := exponent (exponentBounds x).1
    case' true =>
      wp_auto
      wp_apply wp_float64_mul as %fr %hm
      obtain ⟨he, hr⟩ := double hx hm
      have bk := exponent (exponentBounds x).2
    all_goals
      -- Each operation yields an encoding equality and a bound for the next step.
      wp_apply wp_float64_sub as %f %hf
      obtain ⟨ef, bf⟩ := subtractOne hr hf
      wp_apply wp_float64_add as %den %hd
      obtain ⟨ed, bd⟩ := denominator bf hd
      wp_apply wp_float64_div as %s %hs
      obtain ⟨es, bs⟩ := quotient bf bd hs
      wp_apply wp_float64_mul as %s2 %hs2
      obtain ⟨es2, bs2⟩ := mul hs2 bs bs (by decide)
      wp_apply wp_float64_mul as %s4 %hs4
      obtain ⟨es4, bs4⟩ := mul hs4 bs2 bs2 (by decide)
      -- Evaluate the two parts of the polynomial using |s| ≤ 1 and |Li| ≤ 1.
      wp_apply wp_float64_mul as %a7 %ha7
      obtain ⟨ea7, ba7⟩ := mul ha7 bs4 (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) (by decide)
      wp_apply wp_float64_add as %a5 %ha5
      obtain ⟨ea5, ba5⟩ := add ha5 (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) ba7 (by decide)
      wp_apply wp_float64_mul as %b5 %hb5
      obtain ⟨eb5, bb5⟩ := mul hb5 bs4 ba5 (by decide)
      wp_apply wp_float64_add as %a3 %ha3
      obtain ⟨ea3, ba3⟩ := add ha3 (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) bb5 (by decide)
      wp_apply wp_float64_mul as %b3 %hb3
      obtain ⟨eb3, bb3⟩ := mul hb3 bs4 ba3 (by decide)
      wp_apply wp_float64_add as %a1 %ha1
      obtain ⟨ea1, ba1⟩ := add ha1 (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) bb3 (by decide)
      wp_apply wp_float64_mul as %t1 %ht1
      obtain ⟨et1, bt1⟩ := mul ht1 bs2 ba1 (by decide)
      wp_apply wp_float64_mul as %a6 %ha6
      obtain ⟨ea6, ba6⟩ := mul ha6 bs4 (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) (by decide)
      wp_apply wp_float64_add as %a4 %ha4
      obtain ⟨ea4, ba4⟩ := add ha4 (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) ba6 (by decide)
      wp_apply wp_float64_mul as %b4 %hb4
      obtain ⟨eb4, bb4⟩ := mul hb4 bs4 ba4 (by decide)
      wp_apply wp_float64_add as %a2 %ha2
      obtain ⟨ea2, ba2⟩ := add ha2 (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) bb4 (by decide)
      wp_apply wp_float64_mul as %t2 %ht2
      obtain ⟨et2, bt2⟩ := mul ht2 bs4 ba2 (by decide)
      wp_apply wp_float64_add as %r %hr
      obtain ⟨er, br⟩ := add hr bt1 bt2 (by decide)
      -- Reconstruct the result with the high and low parts of ln(2).
      wp_apply wp_float64_mul as %half %hhalf
      obtain ⟨ehalf, bhalf⟩ := mul hhalf (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) bf (by decide)
      wp_apply wp_float64_mul as %hfsq %hhfsq
      obtain ⟨ehfsq, bhfsq⟩ := mul hhfsq bhalf bf (by decide)
      wp_apply wp_float64_mul as %high %hhigh
      obtain ⟨ehigh, bhigh⟩ := mul hhigh bk (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) (by decide)
      wp_apply wp_float64_add as %u %hu
      obtain ⟨eu, bu⟩ := add hu bhfsq br (by decide)
      wp_apply wp_float64_mul as %v %hv
      obtain ⟨ev, bv⟩ := mul hv bs bu (by decide)
      wp_apply wp_float64_mul as %low %hlow
      obtain ⟨elow, blow⟩ := mul hlow bk (show Bounded _ 1 from ⟨false, _, rfl, by decide +kernel⟩) (by decide)
      wp_apply wp_float64_add as %w %hw
      obtain ⟨ew, bw⟩ := add hw bv blow (by decide)
      wp_apply wp_float64_sub as %p %hp
      obtain ⟨ep, bp⟩ := sub hp bhfsq bw (by decide)
      wp_apply wp_float64_sub as %q %hq
      obtain ⟨eq, bq⟩ := sub hq bp bf (by decide)
      wp_apply wp_float64_sub as %y %hy
      obtain ⟨ey, _⟩ := sub hy bhigh bq (by decide)
      iapply HΦ; ipureintro; intro _
      change reduce (math.logFraction x) = _ at branch
      rw [ey, eq, ep, ew, elow, ev, eu, ehigh, ehfsq, ehalf, er, et2, ea2, eb4, ea4, ea6,
        et1, ea1, eb3, ea3, eb5, ea5, ea7, es4, es2, es, ed, ef]
      unfold math.portableLog
      simp only [branch, Bool.false_eq_true, ite_false, ite_true]
      try rw [he]
      rfl
  -- Outside the domain only safety is required.
  wp_auto
  repeat' (first
    | (iapply HΦ; ipureintro; exact fun h => absurd h hx)
    | (wp_apply wp_IsNaN; (try wp_auto))
    | (wp_apply wp_IsInf as %_ -; (try wp_auto))
    | (wp_apply wp_NaN; (try wp_auto))
    | (wp_apply wp_Inf as %_ -; (try wp_auto))
    | (wp_apply wp_Frexp as %_ %_ -; (try wp_auto))
    | (wp_apply wp_float64_mul as %_ -; (try wp_auto))
    | (wp_apply wp_float64_add as %_ -; (try wp_auto))
    | (wp_apply wp_float64_sub as %_ -; (try wp_auto))
    | (wp_apply wp_float64_div as %_ -; (try wp_auto))
    | wp_if_destruct
    | (wp_if_bool; wp_if_destruct))

end proof

end Perennial
