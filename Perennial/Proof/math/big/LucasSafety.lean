/- Exclude an unsigned subtraction underflow in Go's final Lucas loop. -/
module

public import Perennial.Proof.math.big.LucasMultiples
public import Perennial.Proof.math.big.LucasDiscriminant

@[expose] public section

namespace Perennial.math.big

theorem OddPrime.lucas_prev {q : Int} (hp : OddPrime q) (p : Int)
    (pos : jacobiSymbol (p*p-4) q = 1) : lucasV p (q.toNat-1)%q = 2%q := by
  have large := hp.large
  have h := hp.lucas_next p
  have prev : lucasV p (q.toNat-1) = p*lucasV p q.toNat - lucasV p (q.toNat+1) := by
    rw [show q.toNat+1 = q.toNat-1+2 by omega,lucasV,show q.toNat-1+1 = q.toNat by omega]
    omega
  apply OddPrime.cancel_mod hp.cancel_two
  rw [prev,Int.mul_sub,Int.sub_emod,h,pos,Int.mul_emod 2 (p*_ ) q,Int.mul_emod p _ q,
    hp.lucas_index,← Int.mul_emod p p q,← Int.mul_emod,← Int.sub_emod]
  congr 1; grind

theorem lucas_prime_factor {q p : Int} {k r : Nat} (hp : OddPrime q)
    (large : 3 < q) (one : lucasV p k % q = 1) (dvd : 3^r ∣ k) :
    q % 3^(r+1) = 1 % 3^(r+1) ∨ q % 3^(r+1) = (-1) % 3^(r+1) := by
  have d (m : Nat) (h : lucasV p m % q = 2%q) : (3:Int)^(r+1) ∣ (m:Int) := by
    exact_mod_cast lucas_period_dvd large one h r dvd
  have := jacobi_range (p*p-4) q
  rcases show jacobiSymbol (p*p-4) q = -1 ∨ jacobiSymbol (p*p-4) q = 0 ∨
      jacobiSymbol (p*p-4) q = 1 by omega with neg | zero | pos
  · right
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.sub_neg]
    have e := d _ (hp.lucas_end p neg)
    rw [show ((q.toNat+1:Nat):Int) = q+1 by omega] at e
    exact Int.emod_eq_zero_of_dvd e
  · have h : lucasV p 2 % q = 2%q := by
      change (p*p-2)%q = 2%q
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show p*p-2-2 = p*p-4 by omega]
      exact hp.residues.zero _ zero
    have := lucas_three large one h 2 (Nat.dvd_mul_left _ _)
    omega
  · left
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have e := d _ (hp.lucas_prev p pos)
    rw [show ((q.toNat-1:Nat):Int) = q-1 by omega] at e
    exact Int.emod_eq_zero_of_dvd e

private theorem signs_product {a b m : Int}
    (ha : a%m = 1%m ∨ a%m = (-1)%m) (hb : b%m = 1%m ∨ b%m = (-1)%m) :
    (a*b)%m = 1%m ∨ (a*b)%m = (-1)%m := by
  rw [Int.mul_emod]
  rcases ha with h | h <;> rcases hb with g | g <;>
    rw [h,g,← Int.mul_emod] <;> simp

private theorem signs_factors {n m : Int} (odd : n%2 = 1) (three : n%3 ≠ 0)
    (prime : ∀ q, OddPrime q → 3 < q → q ∣ n → q%m = 1%m ∨ q%m = (-1)%m)
    (a : Int) (pos : 0 < a) (div : a ∣ n) : a%m = 1%m ∨ a%m = (-1)%m := by
  by_cases unit : a = 1
  · exact .inl (by rw [unit])
  by_cases all : ∀ d : Int, 0 < d → d ∣ a → d = 1 ∨ d = a
  · have ao : a%2 = 1 := by
      apply Classical.byContradiction
      intro h
      have := Int.emod_eq_zero_of_dvd (Int.dvd_trans
        (Int.dvd_of_emod_eq_zero (by omega : a%2 = 0)) div)
      omega
    have ne : a ≠ 3 := by
      intro e
      subst a
      exact three (Int.emod_eq_zero_of_dvd div)
    exact prime a ⟨by omega,ao,all⟩ (by omega) div
  obtain ⟨d,bad⟩ := Classical.not_forall.mp all
  obtain ⟨pd,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨⟨e,eq⟩,bad⟩ := Classical.not_forall.mp bad
  obtain ⟨nd,ne⟩ := not_or.mp bad
  have pe : 0 < e := Int.pos_of_mul_pos_right (by omega : 0 < d*e) (by omega)
  have lo := Int.mul_lt_mul_of_pos_right (by omega : 1 < d) pe
  have lt := Int.le_of_dvd pos (show d ∣ a from ⟨_,eq⟩)
  have hd := signs_factors odd three prime d pd (Int.dvd_trans ⟨_,eq⟩ div)
  have he := signs_factors odd three prime e pe (Int.dvd_trans ⟨d,by rw [eq,Int.mul_comm]⟩ div)
  rw [eq]
  exact signs_product hd he
termination_by a.toNat
decreasing_by all_goals omega

private theorem drop_twos (m z : Int) (odd : m%2 = 1) (e : Nat)
    (d : m ∣ z * 2^e) : m ∣ z := by
  induction e with
  | zero => simpa using d
  | succ e ih =>
    have c : Gauss.cancels 2 m := by
      apply Gauss.cancels.flip _ (by decide)
      intro x dvd
      have h := Int.emod_eq_zero_of_dvd dvd
      rw [Int.mul_emod,odd,Int.one_mul,Int.emod_emod] at h
      exact Int.dvd_of_emod_eq_zero h
    rw [Int.pow_succ,← Int.mul_assoc,Int.mul_comm] at d
    exact ih (c _ d)

theorem lucas_term_ne_one {n p : Int} (large : 5 ≤ n) (odd : n%2 = 1) (three : n%3 ≠ 0)
    (neg : jacobiSymbol (p*p-4) n = -1) (t : Nat) : lucasTerm n p t ≠ 1 := by
  intro one
  let k := lucasIndex n t
  have pos : 0 < n := by omega
  have ne := Gauss.lucas_mod_three pos odd p neg k one
  have step (r : Nat) (dvd : (3:Int)^r ∣ n+1) : (3:Int)^(r+1) ∣ n+1 := by
    have dk : 3^r ∣ k := by
      have mo : (3:Int)^r%2 = 1 := by
        clear dvd
        induction r with
        | zero => rfl
        | succ r ih => rw [Int.pow_succ,Int.mul_emod,ih]; decide
      have d := Int.mul_ediv_cancel' (Int.two_pow_trailingZeros_dvd (show n+1 ≠ 0 by omega))
      have od : (3:Int)^r ∣ oddPart (n+1) := by
        apply drop_twos _ _ mo (n+1).trailingZeros
        rw [Int.mul_comm,oddPart,Int.shiftRight_eq_div_pow,Int.natCast_pow,Int.cast_ofNat_Int,d]
        exact dvd
      have ho := (oddPart_bounds (n+1) (by omega)).1
      have h : (3:Int)^r ∣ ((oddPart (n+1)).toNat : Int) := by
        rwa [Int.toNat_of_nonneg (by omega)]
      have h' : 3^r ∣ (oddPart (n+1)).toNat := by exact_mod_cast h
      exact Nat.dvd_trans h' (Nat.dvd_mul_right _ _)
    have prime (q : Int) (hp : OddPrime q) (l : 3 < q) (d : q ∣ n) :
        q % 3^(r+1) = 1 % 3^(r+1) ∨ q % 3^(r+1) = (-1) % 3^(r+1) := by
      apply lucas_prime_factor (p := p) hp l _ dk
      rw [← Int.emod_emod_of_dvd _ d,show lucasV p k % n = 1 from one,
        Int.emod_eq_of_lt (by decide) (by omega)]
    rcases signs_factors odd three prime n pos (Int.dvd_refl _) with h | h
    · have d : (3:Int) ∣ 3^(r+1) := by rw [Int.pow_succ]; exact Int.dvd_mul_left _ _
      rw [← Int.emod_emod_of_dvd n d,h,Int.emod_emod_of_dvd _ d] at ne
      exact absurd rfl ne
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,Int.sub_neg] at h
    exact Int.dvd_of_emod_eq_zero h
  have all (r : Nat) : (3:Int)^r ∣ n+1 := by
    induction r with
    | zero => simp
    | succ r ih => exact step r ih
  have lt (r : Nat) : (r:Int) < 3^r := by
    induction r with
    | zero => decide
    | succ r ih => rw [Int.pow_succ,Int.natCast_succ]; omega
  have := Int.le_of_dvd (by omega : 0 < n+1) (all (n+1).toNat)
  have := lt (n+1).toNat
  omega

end Perennial.math.big
