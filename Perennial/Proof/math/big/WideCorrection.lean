/-
Correction in recursive division. The loops allow two iterations, but
the estimate can only need one decrement. A corrected product retains
its original slice length, which matters for cmp and the final subVV.
-/
module

public import Perennial.Proof.math.big.DivisionGuess
public import Perennial.Proof.math.big.WideSubtract
public import Perennial.Spec.math.big.nat__cmp

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- A product with a leading zero may only be compared to a normalized
window whose length is at least as large. -/
def comparableProduct (ps : List w64) (R : Int) : Prop :=
  natNormalized ps ∨ ∀ rs : List w64, natValue rs = R → ps.length ≤ rs.length

/-- The first iteration can start with an excessive quotient. Every later
iteration already has the exact quotient and needs only the final subtraction. -/
structure Correction (U D L : Int) (i : Nat) (qs ps rs : List w64) : Prop where
  product : natValue ps = natValue qs * L
  compare : comparableProduct ps (natValue rs)
  division : U = natValue qs * D + natValue rs
  bound : natValue rs - natValue ps < D + L
  excess : natValue rs < natValue ps →
    i = 0 ∧ natNormalized ps ∧ ∃ n B s, WideEstimate n B s U D L (natValue qs) (natValue rs)

namespace Correction

variable {U D L : Int} {i : Nat} {qs ps rs : List w64}

theorem start {n B s : Nat} (e : WideEstimate n B s U D L (natValue qs) (natValue rs))
    (hp : natNormalized ps) (he : natValue ps = natValue qs * L) :
    Correction U D L 0 qs ps rs := by
  refine ⟨he, .inl hp, e.div, ?_, fun _ => ⟨rfl, hp, n, B, s, e⟩⟩
  have := e.rem
  have := e.low
  have := natValue_nonneg ps
  omega

variable (st : Correction U D L i qs ps rs)
include st

theorem ready (hi : i ≠ 0) : natValue ps ≤ natValue rs := by
  apply Classical.byContradiction
  intro h
  exact hi (st.excess (by omega)).1

theorem keep (h : natValue ps ≤ natValue rs) : Correction U D L (i+1) qs ps rs :=
  ⟨st.product, st.compare, st.division, st.bound, fun he => by omega⟩

/-- Both subtractions are nonnegative and adding the high divisor back
fits in the window occupied by the original dividend. -/
theorem permits (h : natValue rs < natValue ps) :
    0 < natValue qs ∧ L ≤ natValue ps ∧ natValue rs + D ≤ U := by
  obtain ⟨_, _, _, _, _, e⟩ := st.excess h
  rw [st.product] at h
  have he := e.correct h
  have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ natValue qs by omega) e.low.1
  rw [Int.one_mul, ← st.product] at this
  exact ⟨he.1, this, he.2.1⟩

theorem decrement (h : natValue rs < natValue ps) (qs' ps' rs' : List w64)
    (hq : natValue qs' = natValue qs - 1) (hl : ps'.length = ps.length)
    (hp : natValue ps' = natValue ps - L) (hr : natValue rs' = natValue rs + D) :
    Correction U D L (i+1) qs' ps' rs' := by
  obtain ⟨_, hn, _, _, _, e⟩ := st.excess h
  rw [st.product] at h
  have he := e.correct h
  have he' : natValue ps' = (natValue qs - 1) * L := by
    rw [hp, st.product, Int.sub_mul, Int.one_mul]
  refine ⟨by rw [hq, he'], .inr ?_, by rw [hq, hr]; exact he.2.2.1,
    by rw [he', hr]; exact he.2.2.2.2.2, ?_⟩
  · intro ys hy
    rw [hl]
    exact e.corrected_length ps ys hn st.product (hy.trans hr)
  intro hlt
  have := he.2.2.2.1
  omega

theorem finish (h : natValue ps ≤ natValue rs) :
    ps.length ≤ rs.length ∧ U = natValue qs * (D+L) + (natValue rs - natValue ps) ∧
      natValue rs - natValue ps < D+L := by
  refine ⟨?_, ?_, st.bound⟩
  · rcases st.compare with hp | hp
    · exact Nat.le_of_not_lt fun hl => (Int.not_lt.mpr h) (natValue_lt_of_length_lt rs ps hp hl)
    exact hp rs rfl
  rw [Int.mul_add, ← st.product]
  have := st.division
  omega

end Correction


theorem positive_cmp (x y : Int) :
    sint.Z (W64 0) < sint.Z (W64 (x-y).sign) ↔ y < x := by
  rcases Int.lt_trichotomy x y with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg (by omega)]
    exact iff_of_false (by decide) (by omega)
  · rw [h, Int.sub_self]
    exact iff_of_false (by decide) (by omega)
  rw [Int.sign_eq_one_of_pos (by omega)]
  exact iff_of_true (by decide) h

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Compare to the normalized prefix returned by uu.norm(), keeping the
entire dividend for the following in-place operations. -/
theorem wp_cmp_window (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (p u a : GoSlice) (ps rs : List w64) (hp : comparableProduct ps (natValue rs))
    (ha : a = slice.slice u w64 (W64 0) a.len ∧ 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z u.len ∧
          natNormalized (rs.take (sint.nat a.len)) ∧
          natValue (rs.take (sint.nat a.len)) = natValue rs) :
    {{ (p ↦* ps ∗ u ↦* rs : IProp GF) }}
      (App (Val (p @!! nat.ty @!! go!"cmp")) (Val #a))
    {{ RET #(W64 (natValue ps - natValue rs).sign); p ↦* ps ∗ u ↦* rs }} := by
  iintro %Φ ⟨Hp, Hu⟩ HΦ
  obtain ⟨he, h0, hl, hn, hv⟩ := ha
  have cut := ownSlice_split_all (GF := GF) a.len u (DFrac.own 1) rs ⟨h0, hl⟩
  rw [← he] at cut
  icases cut.1 $$ Hu with ⟨Hlo, Hhi⟩
  have h : (rs.take (sint.nat a.len)).length < ps.length → natNormalized ps := by
    intro hlt
    rcases hp with hp | hp
    · exact hp
    have := hp _ hv
    omega
  wp_apply wp_cmp p a ps _ _ _ h (fun _ => hn) $$ [$Hp $Hlo] as ⟨Hp, Hlo⟩
  ihave Hu := cut.2 $$ [$Hlo $Hhi]
  rw [hv]
  iapply HΦ
  iframe

end Perennial.math.big
