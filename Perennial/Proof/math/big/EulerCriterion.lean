/- Euler's criterion for the Jacobi symbol computed by Go. -/
module

public import Perennial.Proof.math.big.Reciprocity
public import Perennial.Proof.math.big.TonelliState

@[expose] public section

namespace Perennial.math.big

/-- An odd integer greater than one with no nontrivial positive divisors. -/
structure OddPrime (p : Int) : Prop where
  large : 1 < p
  odd : p%2 = 1
  prime : ∀ d : Int, 0 < d → d ∣ p → d = 1 ∨ d = p

namespace Gauss

variable {a b p : Int}

theorem cancel_prime (hp : OddPrime p) (ne : ¬p ∣ a) : cancels a p := by
  have large := hp.large
  have pos : 0 < (Int.gcd p a : Int) := by
    have := Int.gcd_dvd_left p a
    by_cases zero : Int.gcd p a = 0
    · rw [zero] at this; simp at this; omega
    omega
  have eq := (hp.prime _ pos (Int.gcd_dvd_left p a)).resolve_right
    (fun h => ne (h ▸ Int.gcd_dvd_right p a))
  intro z hz
  have := Int.dvd_gcd_mul_iff_dvd_mul.mpr hz
  rwa [eq,Int.one_mul] at this

theorem cancels.product {l : List Int} (h : ∀ i ∈ l, cancels i p) :
    cancels (prod l id) p := by
  induction l with
  | nil => intro z hz; simpa using hz
  | cons i l ih =>
    intro z hz
    rw [prod_cons,id,Int.mul_assoc] at hz
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) z (h i (by simp) _ hz)

theorem prod_mod {l : List Int} {f g : Int → Int} (h : ∀ i ∈ l, f i%p = g i%p) :
    prod l f % p = prod l g % p := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [prod_cons,prod_cons,Int.mul_emod,h i (by simp),
      ih (fun j hj => h j (List.mem_cons_of_mem _ hj)),← Int.mul_emod]

theorem gauss_lemma (hp : OddPrime p) (h : cancels a p) :
    a^(p/2).toNat % p = symbol a p % p := by
  have large := hp.large
  have pos : 0 < p := by omega
  have can : cancels (prod (reps p) id) p := by
    apply cancels.product
    intro i hi
    rw [mem pos] at hi
    apply cancel_prime hp
    exact fun d => by have := Int.le_of_dvd hi.1 d; omega
  have term : ∀ i ∈ reps p, a*i%p = (parity p (a*i%p)*fold p (a*i%p))%p := by
    intro i _
    unfold parity fold
    split
    · rw [Int.one_mul,Int.emod_emod]
    · rw [Int.neg_one_mul,Int.neg_sub,Int.sub_emod_right,Int.emod_emod]
  have eq := prod_mod (p := p) (l := reps p) (f := fun i => a*i)
    (g := fun i => parity p (a*i%p)*fold p (a*i%p)) term
  rw [prod_mul,prod_mul,prod_const,show (reps p).length = (p/2).toNat by simp [reps],
    prod_fold h pos (fun x => x)] at eq
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,← Int.sub_mul,Int.mul_comm] at eq
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    (Int.emod_eq_zero_of_dvd (can _ (Int.dvd_of_emod_eq_zero eq)))

theorem symbol_nonzero (a p : Int) : symbol a p ≠ 0 := by
  unfold symbol
  generalize reps p = l
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [prod_cons]; exact Int.mul_ne_zero (by unfold parity; split <;> decide) ih

end Gauss


theorem OddPrime.jacobi_eq {p a : Int} (hp : OddPrime p) (ne : ¬p ∣ a) :
    jacobiSymbol a p = Gauss.symbol a p := by
  have := hp.large
  rw [jacobiSymbol,ite_eq_right (by omega),Int.one_mul,show (p.natAbs:Int) = p by omega]
  exact Gauss.jacobi _ _ (Gauss.cancel_prime hp ne) (by omega) hp.odd

theorem OddPrime.residues {p : Int} (hp : OddPrime p) : ResidueLaws p := by
  have large := hp.large
  have odd := hp.odd
  refine ⟨large,odd,?_,?_,?_,?_⟩
  · intro a
    by_cases dvd : p ∣ a
    · have h := Int.emod_eq_zero_of_dvd dvd
      rw [jacobiSymbol,ite_eq_right (by omega),Int.one_mul,show (p.natAbs:Int) = p by omega,
        jacobi_multiple a p large h,Int.zero_emod]
      have pos : 0 < ((p-1)/2).toNat := by omega
      generalize ((p-1)/2).toNat = n at *
      cases n with
      | zero => omega
      | succ n => rw [Int.pow_succ,Int.mul_emod,h,Int.mul_zero,Int.zero_emod]
    rw [hp.jacobi_eq dvd,show (p-1)/2 = p/2 by omega]
    exact Gauss.gauss_lemma hp (Gauss.cancel_prime hp dvd)
  · intro a he
    have d : p ∣ (a-1)*(a+1) := by
      rw [show (a-1)*(a+1) = a^2-1 by grind]
      exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
        (he.trans (Int.emod_eq_of_lt (by decide) large).symm))
    by_cases h : p ∣ a-1
    · left
      have eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
      rwa [Int.emod_eq_of_lt (by decide) large] at eq
    right
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [Int.sub_neg]
    exact Int.emod_eq_zero_of_dvd (Gauss.cancel_prime hp h _ d)
  · intro h
    have ne : ¬p ∣ 2 := fun d => by have := Int.le_of_dvd (show (0:Int)<2 by decide) d; omega
    rw [hp.jacobi_eq ne,Gauss.two (by omega) odd,ite_eq_left (.inr h)]
  · intro a h
    apply Int.emod_eq_zero_of_dvd
    apply Classical.byContradiction; intro ne
    rw [hp.jacobi_eq ne] at h
    exact Gauss.symbol_nonzero _ _ h

end Perennial.math.big
