/- Exact decisions in the range covered by the unconditional Lucas search bound. -/
module

public import Perennial.Proof.math.big.Primality

@[expose] public section

namespace Perennial.math.big

private def candidate (d : Nat) : Bool :=
  decide (1 < d ∧ d%2 = 1) && !smallFactor d

private def factors (limit : Nat) : List Nat :=
  (List.range limit).filter candidate

private def failsTwo (n : Int) : Bool :=
  decide (millerValue n 2 0 ≠ 1) &&
    (List.range (n-1).trailingZeros).all fun i => decide (millerValue n 2 i ≠ n-1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem pairs_fail :
    ((factors 101).all fun d => (factors 170).all fun e =>
      decide (10002 < d*e) || failsTwo (d*e : Nat)) = true := by
  decide +kernel

private theorem candidate_of_factor {n d : Int} (odd : n%2 = 1) (clean : smallFactor n = false)
    (large : 1 < d) (dvd : d ∣ n) : candidate d.toNat = true := by
  have parity : d%2 = 1 := by
    by_cases h : d%2 = 0
    · have := Int.emod_eq_zero_of_dvd (Int.dvd_trans (Int.dvd_of_emod_eq_zero h) dvd)
      omega
    omega
  have free : smallFactor d ≠ true := by
    intro h
    obtain ⟨p,hp,div⟩ := List.any_eq_true.mp h
    have hit : smallFactor n = true := List.any_eq_true.mpr
      ⟨p,hp,decide_eq_true (Int.emod_eq_zero_of_dvd
        (Int.dvd_trans (Int.dvd_of_emod_eq_zero (of_decide_eq_true div)) dvd))⟩
    simp [clean] at hit
  simp only [candidate,Int.toNat_of_nonneg (show 0 ≤ d by omega),Bool.and_eq_true,
    decide_eq_true_eq,Bool.not_eq_true']
  exact ⟨by omega,by simpa using free⟩

private theorem pair_rejected {n d e : Int} (eq : n = d*e) (hd : 1 < d) (he : d ≤ e)
    (limit : n ≤ 10002) (odd : n%2 = 1) (clean : smallFactor n = false) :
    ¬strongPass n 2 := by
  have cd := candidate_of_factor odd clean hd (show d ∣ n from ⟨e,eq⟩)
  have ce := candidate_of_factor odd clean (show 1 < e by omega)
    (show e ∣ n from ⟨d,eq.trans (Int.mul_comm _ _)⟩)
  have lo : 59 ≤ d := by
    by_cases small : d.toNat < 59
    · have no : d.toNat ∈ factors 59 := List.mem_filter.mpr ⟨List.mem_range.mpr small,cd⟩
      rw [show factors 59 = [] by decide +kernel] at no
      contradiction
    omega
  have dl : d.toNat < 101 := by
    have h := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ d by omega)
    by_cases lt : 101 ≤ d
    · have := Int.mul_le_mul_of_nonneg_right lt (show 0 ≤ d by omega)
      omega
    omega
  have el : e.toNat < 170 := by
    have := Int.mul_le_mul_of_nonneg_right lo (show 0 ≤ e by omega)
    omega
  have check := List.all_eq_true.mp (List.all_eq_true.mp pairs_fail d.toNat
    (List.mem_filter.mpr ⟨List.mem_range.mpr dl,cd⟩)) e.toNat
    (List.mem_filter.mpr ⟨List.mem_range.mpr el,ce⟩)
  have val : ((d.toNat * e.toNat : Nat) : Int) = n := by
    rw [Int.natCast_mul,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),eq]
  have le : ¬10002 < d.toNat * e.toNat := by omega
  simp only [decide_eq_false le,Bool.false_or,val,failsTwo,Bool.and_eq_true,decide_eq_true_eq] at check
  rintro (hit | ⟨i,lt,hit⟩)
  · exact check.1 hit
  exact of_decide_eq_true (List.all_eq_true.mp check.2 i (List.mem_range.mpr lt)) hit

private theorem small_table {n : Int} (hit : smallPrime n = true) : n = 2 ∨ OddPrime n := by
  have good : ∀ a : Fin 64, smallPrime a.val = true → ∀ b : Fin 64,
      0 < b.val → a.val % b.val = 0 → b.val = 1 ∨ b.val = a.val := by decide +kernel
  have values := hit
  simp [smallPrime] at values
  by_cases two : n = 2
  · exact .inl two
  right
  refine ⟨by omega,by omega,?_⟩
  intro d pos dvd
  have le := Int.le_of_dvd (show 0 < n by omega) dvd
  have rem := Int.emod_eq_zero_of_dvd dvd
  have h := good ⟨n.toNat,by omega⟩ (by simpa [Int.toNat_of_nonneg (show 0 ≤ n by omega)] using hit)
    ⟨d.toNat,by omega⟩ (by simp; omega) (by
      apply Int.ofNat_eq_zero.mp
      rw [Int.natCast_emod,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),rem])
  simp at h; omega

/-- Within the unconditional Lucas range, the prime table, small factors and
the final base-two round already rule out every composite. -/
theorem probableResult.exact_small {n : Int} {count : Nat} {b : Bool}
    (h : probableResult n count b) (limit : n ≤ 10002) (round : 0 < count) :
    b = true ↔ n = 2 ∨ OddPrime n := by
  constructor
  · rintro rfl
    unfold probableResult at h
    split at h
    · exact small_table h.symm
    split at h
    · contradiction
    rename_i large clear
    obtain ⟨mr,hm,hr⟩ := h
    cases mr
    · contradiction
    change passedRounds n true count count at hm
    obtain ⟨a,base,pass⟩ := hm (count-1) (by omega)
    rw [base.2.2 (by omega) rfl] at pass
    obtain ⟨parity,free⟩ := not_or.mp clear
    have odd : n%2 = 1 := by omega
    have clean := Bool.not_eq_true _ |>.mp free
    right
    refine ⟨by omega,odd,?_⟩
    intro d pos dvd
    obtain ⟨e,eq⟩ := dvd
    have pe := Int.pos_of_mul_pos_right (show 0 < d*e by omega) pos
    by_cases unit : d = 1
    · exact .inl unit
    by_cases one : e = 1
    · rw [one,Int.mul_one] at eq; exact .inr eq.symm
    by_cases le : d ≤ e
    · exact absurd pass (pair_rejected eq (by omega) le limit odd clean)
    exact absurd pass (pair_rejected (eq.trans (Int.mul_comm _ _)) (by omega) (by omega) limit odd clean)
  rintro (rfl | prime)
  · exact h
  exact h.accept prime

end Perennial.math.big
