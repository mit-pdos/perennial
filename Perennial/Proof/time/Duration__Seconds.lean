/-
The proof of `time.Duration.Seconds`.

`d.Seconds()` is `float64(sec) + float64(nsec)/1e9` with `sec = d / Second` and
`nsec = d % Second`. Both conversions are exact (`|sec| < 2 ^ 34`, `|nsec| < 10 ^ 9`, both below
`2 ^ 53`: `decode_int64ToFloat64`); `nsec / 1e9` rounds into `[0, 1]` (or `[-1, 0]`), exactly `0`
when `nsec = 0` (`round_between`); and the sum, between the integers `sec` and `sec ± 1`, rounds
between them (`float64Add_between_int`).
-/
module

public import Perennial.Spec.time.Duration__Seconds
public import Perennial.Golang.Theory.FloatRound

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode ieee754

namespace time.Duration.Seconds

/-- `1e9`, the constant `Seconds` divides by. -/
theorem decode_1e9 : binary64.decode (W64 4741671816366391296) = .finite false 1000000000 := by
  decide +kernel

/-- `Seconds`'s value: with `sec = d / 1e9` and `nsec = d % 1e9`, `float64(sec) + float64(nsec)/1e9`
is finite and within one of `sec`, toward `d`'s sign, and exactly `sec` if `nsec = 0`; strictly
above `sec` if `0 < nsec` and `d < 2 ^ 53` (then `sec < 2 ^ 24`, where the spacing of the floats is at
most `2 ^ -29`, and the rounded `nsec / 1e9 ≥ 1e-9` is more than half of it: `float64Add_gt`). -/
theorem value (d q f : w64)
    (Hq : float64Encodes
      (float64Div (int64ToFloat64 (BitVec.srem d (W64 1000000000))) (W64 4741671816366391296)) q)
    (Hf : float64Encodes (float64Add (int64ToFloat64 (BitVec.sdiv d (W64 1000000000))) q) f) :
    ∃ s m, binary64.decode f = .finite s m ∧
      (0 ≤ sint.Z d → (((sint.Z d).tdiv 1000000000 : Int) : Rat) ≤ signed s m ∧
        signed s m ≤ (((sint.Z d).tdiv 1000000000 : Int) : Rat) + 1) ∧
      (sint.Z d < 0 → (((sint.Z d).tdiv 1000000000 : Int) : Rat) - 1 ≤ signed s m ∧
        signed s m ≤ (((sint.Z d).tdiv 1000000000 : Int) : Rat)) ∧
      ((sint.Z d).tmod 1000000000 = 0 →
        signed s m = (((sint.Z d).tdiv 1000000000 : Int) : Rat)) ∧
      (0 ≤ sint.Z d → sint.Z d < 2 ^ 53 → (sint.Z d).tmod 1000000000 ≠ 0 →
        (((sint.Z d).tdiv 1000000000 : Int) : Rat) < signed s m) := by
  have hc : (W64 1000000000).toInt = 1000000000 := by decide +kernel
  have hsec : (BitVec.sdiv d (W64 1000000000)).toInt = d.toInt.tdiv 1000000000 := by
    rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr (by decide +kernel)), hc]
  have hnsec : (BitVec.srem d (W64 1000000000)).toInt = d.toInt.tmod 1000000000 := by
    rw [BitVec.toInt_srem, hc]
  simp only [sint.Z]
  generalize hx : d.toInt = x at hsec hnsec
  generalize hQ : x.tdiv 1000000000 = Q at hsec
  generalize hR : x.tmod 1000000000 = R at hnsec
  -- the integer facts
  have hx1 : -2 ^ 63 ≤ x := hx ▸ BitVec.le_toInt d
  have hx2 : x < 2 ^ 63 := hx ▸ BitVec.toInt_lt
  have hdm : R + Q * 1000000000 = x := hR ▸ hQ ▸ Int.tmod_add_tdiv_mul x 1000000000
  have hR1 : -1000000000 < R := hR ▸ Int.lt_tmod_of_pos x (by decide)
  have hR2 : R < 1000000000 := hR ▸ Int.tmod_lt_of_pos x (by decide)
  have hRs : (0 ≤ x → 0 ≤ R) ∧ (x < 0 → R ≤ 0) := by
    refine ⟨fun h => hR ▸ Int.tmod_nonneg _ h, fun h => ?_⟩
    have := Int.tmod_nonneg 1000000000 (show 0 ≤ -x by omega)
    rw [Int.neg_tmod, hR] at this
    omega
  have hQa : Q.natAbs ≤ 2 ^ 53 := by omega
  have hRa : R.natAbs ≤ 2 ^ 53 := by omega
  -- the two conversions are exact
  have hd1 := decode_int64ToFloat64 (hsec ▸ hQa)
  rw [hsec] at hd1
  have hd2 := decode_int64ToFloat64 (hnsec ▸ hRa)
  rw [hnsec] at hd2
  -- `nsec / 1e9` rounds into `[0, 1]`, to `0` if `nsec = 0`
  unfold float64Div at Hq
  rw [Format.div_unseal] at Hq
  unfold Format.divDef at Hq
  rw [hd2, decode_1e9] at Hq
  simp only at Hq
  simp only [show ¬ ((1000000000 : Rat) = 0) by decide +kernel, ↓reduceIte] at Hq
  have hinv : (0 : Rat) ≤ (1000000000 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide +kernel))
  have hnR : 0 ≤ ((R.natAbs : Nat) : Rat) / 1000000000 := by
    rw [Rat.div_def]; exact Rat.mul_nonneg Rat.natCast_nonneg hinv
  have hnR1 : ((R.natAbs : Nat) : Rat) / 1000000000 ≤ ((1 : Nat) : Rat) := by
    have : R.natAbs ≤ 1000000000 := by omega
    have : ((R.natAbs : Nat) : Rat) ≤ ((1000000000 : Nat) : Rat) := by exact_mod_cast this
    have := Rat.mul_le_mul_of_nonneg_right this hinv
    rw [Rat.div_def]
    rw [show ((1000000000 : Nat) : Rat) * (1000000000 : Rat)⁻¹ = ((1 : Nat) : Rat) by decide +kernel]
      at this
    exact this
  obtain ⟨r2, hr2, hrep2, hr2a, hr2b⟩ :=
    round_between (decide (R < 0) ^^ false) binary64.rep_zero (binary64.rep_natCast (n := 1) (by decide))
      hnR hnR1
  rw [hr2] at Hq
  have hdq := binary64.decode_of_encodes_rep hrep2 Hq
  have hr20 : R = 0 → r2 = 0 := by
    intro h0
    have h' : ((R.natAbs : Nat) : Rat) / 1000000000 = 0 := by rw [h0]; decide +kernel
    rw [h', binary64.round_rep _ binary64.rep_zero] at hr2
    simp only [FloatValue.finite.injEq] at hr2
    exact hr2.2.symm
  -- the value of `nsec / 1e9`, signed
  have hv2 : (0 ≤ R → 0 ≤ signed (decide (R < 0) ^^ false) r2 ∧
        signed (decide (R < 0) ^^ false) r2 ≤ 1) ∧
      (R ≤ 0 → -1 ≤ signed (decide (R < 0) ^^ false) r2 ∧
        signed (decide (R < 0) ^^ false) r2 ≤ 0) ∧
      (R = 0 → signed (decide (R < 0) ^^ false) r2 = 0) := by
    have h1 : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1] at hr2b
    refine ⟨fun h => ?_, fun h => ?_, fun h => by rw [hr20 h, signed_zero]⟩
    · rw [decide_eq_false (by omega)]
      exact ⟨hr2a, hr2b⟩
    · by_cases hR0 : R = 0
      · rw [hr20 hR0, signed_zero]
        exact ⟨by decide +kernel, Rat.le_refl⟩
      · rw [decide_eq_true (by omega)]
        unfold signed
        simp only [Bool.true_xor]
        refine ⟨Rat.neg_le_neg hr2b, ?_⟩
        have := Rat.neg_le_neg hr2a
        rwa [Rat.neg_zero] at this
  generalize hv : signed (decide (R < 0) ^^ false) r2 = v at hv2
  have hsum : ∀ lo hi : Int, lo.natAbs ≤ 2 ^ 53 → hi.natAbs ≤ 2 ^ 53 → (0 ≤ lo ∨ hi ≤ 0) →
      (lo : Rat) ≤ (Q : Rat) + v → (Q : Rat) + v ≤ (hi : Rat) →
      ∃ s m, binary64.decode f = .finite s m ∧ (lo : Rat) ≤ signed s m ∧ signed s m ≤ (hi : Rat) := by
    intro lo hi h1 h2 h3 h4 h5
    exact float64Add_between_int hd1 hdq Hf h1 h2 h3 (by rwa [signed_natAbs, hv])
      (by rwa [signed_natAbs, hv])
  have hQs1 : 0 ≤ x → 0 ≤ Q := fun h => by have := hRs.1 h; omega
  have hQs2 : x < 0 → Q ≤ 0 := fun h => by have := hRs.2 h; omega
  -- the result is finite
  obtain ⟨s, m, hfm, -, -⟩ : ∃ s m, binary64.decode f = .finite s m ∧ True ∧ True := by
    by_cases h : 0 ≤ x
    · obtain ⟨hv1, hv2'⟩ := hv2.1 (hRs.1 h)
      obtain ⟨s, m, hfm, -⟩ := hsum Q (Q + 1) (by omega) (by omega) (Or.inl (hQs1 h))
        (by grind) (by push_cast; grind)
      exact ⟨s, m, hfm, trivial, trivial⟩
    · obtain ⟨hv1, hv2'⟩ := hv2.2.1 (hRs.2 (by omega))
      obtain ⟨s, m, hfm, -⟩ := hsum (Q - 1) Q (by omega) (by omega) (Or.inr (hQs2 (by omega)))
        (by push_cast; grind) (by grind)
      exact ⟨s, m, hfm, trivial, trivial⟩
  have hval : ∀ lo hi : Int, lo.natAbs ≤ 2 ^ 53 → hi.natAbs ≤ 2 ^ 53 → (0 ≤ lo ∨ hi ≤ 0) →
      (lo : Rat) ≤ (Q : Rat) + v → (Q : Rat) + v ≤ (hi : Rat) →
      (lo : Rat) ≤ signed s m ∧ signed s m ≤ (hi : Rat) := by
    intro lo hi h1 h2 h3 h4 h5
    obtain ⟨s', m', hf', b1, b2⟩ := hsum lo hi h1 h2 h3 h4 h5
    rw [hfm] at hf'
    simp only [FloatValue.finite.injEq] at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    exact ⟨b1, b2⟩
  refine ⟨s, m, hfm, fun h => ?_, fun h => ?_, fun h => ?_, fun h hlt hR0 => ?_⟩
  · obtain ⟨hv1, hv2'⟩ := hv2.1 (hRs.1 h)
    have := hval Q (Q + 1) (by omega) (by omega) (Or.inl (hQs1 h)) (by grind) (by push_cast; grind)
    push_cast at this
    exact this
  · obtain ⟨hv1, hv2'⟩ := hv2.2.1 (hRs.2 h)
    have := hval (Q - 1) Q (by omega) (by omega) (Or.inr (hQs2 h)) (by push_cast; grind) (by grind)
    push_cast at this
    exact this
  · have hv0 := hv2.2.2 h
    have := hval Q Q (by omega) (by omega) (by omega) (by grind) (by grind)
    exact Rat.le_antisymm this.2 this.1
  · -- `0 < nsec` and `sec < 2 ^ 24`: the sum is more than half the spacing `2 ^ -29` above `sec`
    have hRp : 0 < R := by have := hRs.1 h; omega
    have hQ0 : 0 ≤ Q := hQs1 h
    have hQ24 : Q + 1 < 2 ^ 24 := by omega
    -- `nsec / 1e9 ≥ 1e-9` rounds to at least `2 ^ -30 + 2 ^ -60`
    have hrepc : binary64.Rep (((2 ^ 30 + 1 : Nat) : Rat) * pow2 (-60)) :=
      ⟨2 ^ 30 + 1, -60, by decide, by omega, by omega, rfl⟩
    have hcle : ((2 ^ 30 + 1 : Nat) : Rat) * pow2 (-60) ≤ ((R.natAbs : Nat) : Rat) / 1000000000 := by
      have h1R : ((1 : Nat) : Rat) ≤ ((R.natAbs : Nat) : Rat) := by
        exact_mod_cast (show 1 ≤ R.natAbs by omega)
      have hc : ((2 ^ 30 + 1 : Nat) : Rat) * pow2 (-60) ≤ ((1 : Nat) : Rat) * (1000000000 : Rat)⁻¹ := by
        decide +kernel
      rw [Rat.div_def]
      exact Rat.le_trans hc (Rat.mul_le_mul_of_nonneg_right h1R hinv)
    obtain ⟨r3, hr3, -, hc3, -⟩ := round_between (decide (R < 0) ^^ false) hrepc
      (binary64.rep_natCast (n := 1) (by decide)) hcle hnR1
    rw [hr2] at hr3
    simp only [FloatValue.finite.injEq] at hr3
    obtain ⟨-, rfl⟩ := hr3
    have hvc : ((2 ^ 30 + 1 : Nat) : Rat) * pow2 (-60) ≤ v := by
      rw [← hv, decide_eq_false (show ¬ R < 0 by omega)]
      exact hc3
    have hv1 : v ≤ 1 := (hv2.1 (hRs.1 h)).2
    have hA : ((Q.toNat * 2 ^ 29 : Nat) : Rat) * pow2 (-29) = (Q : Rat) := by
      have hQn : ((Q.toNat : Nat) : Rat) = (Q : Rat) := by
        rw [← intCast_natCast, Int.toNat_of_nonneg hQ0]
      rw [Rat.natCast_mul, hQn, ← pow2_natCast, Rat.mul_assoc, ← pow2_add,
        show ((29 : Nat) : Int) + -29 = 0 by rfl, pow2_zero, Rat.mul_one]
    have hQ1 : (((Q + 1).toNat : Nat) : Rat) = (Q : Rat) + 1 := by
      rw [← intCast_natCast, Int.toNat_of_nonneg (by omega), Rat.intCast_add, Rat.intCast_one]
    have hQ24' : (Q : Rat) + 1 < pow2 (-29 + 53) := by
      have e : pow2 (-29 + 53) = ((2 ^ 24 : Int) : Rat) := by decide +kernel
      rw [e, ← Rat.intCast_one, ← Rat.intCast_add]
      exact Rat.intCast_lt_intCast.mpr hQ24
    have hhalf : pow2 (-29 - 1) < ((2 ^ 30 + 1 : Nat) : Rat) * pow2 (-60) := by decide +kernel
    obtain ⟨s', m', hf', hlt'⟩ := float64Add_gt hd1 hdq Hf (A := Q.toNat * 2 ^ 29)
      (B := (Q + 1).toNat) (j := -29) (by omega) (by omega)
      (by rw [signed_natAbs, hv, hA]; grind)
      (by rw [signed_natAbs, hv]; grind)
      (by rw [signed_natAbs, hv, hQ1]; grind)
    rw [hfm] at hf'
    simp only [FloatValue.finite.injEq] at hf'
    obtain ⟨rfl, rfl⟩ := hf'
    rwa [hA] at hlt'

end time.Duration.Seconds

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.Duration.Seconds.wp_proof :
    time.Duration.Seconds.spec (GF := GF) (hG := hG) := by
  intro d
  wp_start
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals
    wp_apply wp_float64_div as %q %Hq
    wp_apply wp_float64_add as %f %Hf
    wp_end
    ipureintro
    exact time.Duration.Seconds.value d q f Hq Hf

end proof

end Perennial
