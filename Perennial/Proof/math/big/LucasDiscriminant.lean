/- The discriminant of a Lucas term and the Jacobi symbol of -3. -/
module

public import Perennial.Proof.math.big.LucasPrime

@[expose] public section

namespace Perennial.math.big

theorem lucas_discriminant (p : Int) (k : Nat) :
    ∃ u v : Int, lucasV p k * lucasV p k - 4 = (p*p-4)*(u*u) ∧
      2*lucasV p (k+1) = p*lucasV p k + (p*p-4)*u ∧ 2*v = lucasV p k + p*u := by
  induction k with
  | zero => exact ⟨0,1,by simp [lucasV],by simp [lucasV]; grind,by simp [lucasV]⟩
  | succ k ih =>
    obtain ⟨u,v,sq,eq,twice⟩ := ih
    refine ⟨v,p*v-u,?_⟩
    rw [show lucasV p (k+2) = p*lucasV p (k+1)-lucasV p k by rfl]
    constructor <;> grind

namespace Gauss

variable {n : Int}

theorem symbol_sq (a n : Int) : symbol a n * symbol a n = 1 := by
  unfold symbol
  rw [← prod_mul]
  have eq (i : Int) : parity n i * parity n i = 1 := by unfold parity; split <;> decide
  simp only [eq,prod_const,Int.one_pow]

theorem symbol_neg_one (pos : 0 < n) (odd : n%2 = 1) :
    symbol (-1) n = reciprocity n 3 := by
  have eq : symbol (-1) n = prod (reps n) (fun _ => -1) := by
    apply prod_congr
    intro i hi
    obtain ⟨lo,hi⟩ := (mem pos).mp hi
    rw [Int.neg_one_mul,show -i = n-i-n by omega,Int.sub_emod_right,
      Int.emod_eq_of_lt (by omega) (by omega),parity,ite_eq_right (by omega)]
  rw [eq,prod_const,← sign_nat]
  simp only [reps,List.length_map,List.length_range',signPow,reciprocity]
  split <;> split <;> omega

theorem lucas_mod_three (pos : 0 < n) (odd : n%2 = 1)
    (p : Int) (neg : jacobiSymbol (p*p-4) n = -1) (k : Nat)
    (one : lucasV p k % n = 1) : n%3 ≠ 1 := by
  intro hn
  have three : cancels 3 n := by
    apply cancels.flip _ (by decide)
    intro z dvd
    have e := Int.emod_eq_zero_of_dvd dvd
    rw [Int.mul_emod,hn,Int.one_mul,Int.emod_emod] at e
    exact Int.dvd_of_emod_eq_zero e
  obtain ⟨u,_,sq,_⟩ := lucas_discriminant p k
  have eq : (p*p-4)*(u*u)%n = (-3)%n := by
    rw [← sq,Int.sub_emod,Int.mul_emod,one,← Int.sub_emod]; rfl
  have can : cancels ((p*p-4)*(u*u)) n := by
    intro z dvd
    have e := Int.emod_eq_zero_of_dvd dvd
    rw [Int.mul_emod,eq,← Int.mul_emod,Int.neg_mul] at e
    exact three _ (Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero e))
  have cu : cancels (u*u) n := by rw [Int.mul_comm] at can; exact can.factor
  have minus : cancels (-1) n := by
    intro z d
    rw [Int.neg_one_mul] at d
    exact Int.dvd_neg.mp d
  unfold jacobiSymbol at neg
  rw [ite_eq_right (by omega),Int.one_mul,show (n.natAbs : Int) = n by omega,
    jacobi _ _ can.factor pos odd] at neg
  have e := congrArg (fun a => symbol a n) eq
  change symbol _ n = symbol _ n at e
  rw [symbol_mod,symbol_mod,symbol_mul cu can.factor pos odd,neg,
    symbol_mul cu.factor cu.factor pos odd,symbol_sq,
    show (-3:Int) = -1*3 by decide,symbol_mul three minus pos odd,
    symbol_neg_one pos odd,exchange three (by decide) pos (by decide) odd,
    ← symbol_mod n 3,hn,show symbol 1 3 = 1 by decide,Int.mul_one] at e
  unfold reciprocity at e
  split at e <;> omega

end Gauss

end Perennial.math.big
