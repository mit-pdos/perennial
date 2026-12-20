/- Strong probable-prime rounds on odd integers. -/
module

public import Perennial.Proof.math.big.EulerCriterion

@[expose] public section

namespace Perennial.math.big

def millerValue (n a : Int) (j : Nat) : Int :=
  a^((oddPart (n-1)).toNat * 2^j) % n

/-- A strong probable-prime test at base a. -/
def strongPass (n a : Int) : Prop :=
  millerValue n a 0 = 1 ∨ ∃ j < (n-1).trailingZeros, millerValue n a j = n-1

def millerBase (n : Int) (force : Bool) (count i : Nat) (a : Int) : Prop :=
  2 ≤ a ∧ a ≤ n-2 ∧ (i+1 = count → force = true → a = 2)

/-- Each completed round passed, with base two used in the final forced round. -/
def passedRounds (n : Int) (force : Bool) (count i : Nat) : Prop :=
  ∀ j < i, ∃ a, millerBase n force count j a ∧ strongPass n a

def millerResult (n : Int) (force : Bool) (count : Nat) (result : Bool) : Prop :=
  if result then passedRounds n force count count
  else ∃ i < count, passedRounds n force count i ∧
    ∃ a, millerBase n force count i a ∧ ¬strongPass n a

theorem passedRounds.next {n a : Int} {force : Bool} {count i : Nat}
    (h : passedRounds n force count i) (base : millerBase n force count i a)
    (pass : strongPass n a) : passedRounds n force count (i+1) := by
  intro j hj
  by_cases he : j = i
  · exact he.symm ▸ ⟨a,base,pass⟩
  exact h j (by omega)

theorem millerValue_zero (n a : Int) :
    millerValue n a 0 = a^(oddPart (n-1)).toNat % n := by simp [millerValue]

theorem miller_square (n a : Int) (j : Nat) :
    millerValue n a (j+1) = millerValue n a j * millerValue n a j % n := by
  unfold millerValue
  rw [Nat.pow_succ,← Nat.mul_assoc, Int.pow_mul,Int.pow_succ,Int.pow_one,← Int.mul_emod]

structure MillerState (n a : Int) (j : Nat) : Prop where
  positive : 0 < j
  first : millerValue n a 0 ≠ 1
  prev : ∀ i < j, millerValue n a i ≠ n-1

namespace MillerState

variable {n a : Int} {j : Nat}

theorem start (first : millerValue n a 0 ≠ 1) (ne : millerValue n a 0 ≠ n-1) :
    MillerState n a 1 := by
  refine ⟨by decide,first,?_⟩
  intro i hi; rwa [show i = 0 by omega]

theorem next (h : MillerState n a j) (ne : millerValue n a j ≠ n-1) :
    MillerState n a (j+1) := by
  refine ⟨by omega,h.first,?_⟩
  intro i hi
  by_cases e : i = j
  · rwa [e]
  exact h.prev i (by omega)

theorem reject_one (h : MillerState n a j) (hn : 3 < n) (eq : millerValue n a j = 1) :
    ¬strongPass n a := by
  rintro (he | ⟨i,_,he⟩)
  · exact h.first he
  by_cases lt : i < j
  · exact h.prev i lt he
  have one : ∀ k, millerValue n a (j+k) = 1 := by
    intro k; induction k with
    | zero => exact eq
    | succ k ih =>
      rw [← Nat.add_assoc,miller_square,ih,Int.one_mul,Int.emod_eq_of_lt (by decide) (by omega)]
  have h1 := one (i-j)
  rw [Nat.add_sub_of_le (by omega)] at h1
  omega

theorem reject_end (h : MillerState n a j) (stop : (n-1).trailingZeros ≤ j) :
    ¬strongPass n a := by
  rintro (he | ⟨i,hi,he⟩)
  · exact h.first he
  exact h.prev i (by omega) he

end MillerState


/-- Under the same arithmetic laws used for modular roots, no admissible
base can witness a failed Miller–Rabin round. -/
theorem ResidueLaws.strongPass {p a : Int} (hp : ResidueLaws p)
    (lo : 2 ≤ a) (hi : a ≤ p-2) : strongPass p a := by
  have neg : (-1:Int)%p = p-1 := by
    rw [Int.neg_emod_eq_sub_emod,Int.emod_eq_of_lt (by omega) (by omega)]
  have descend (j : Nat) (lt : j < (p-1).trailingZeros) (h : millerValue p a j = 1) :
      Perennial.math.big.strongPass p a := by
    induction j with
    | zero => exact Or.inl h
    | succ j ih =>
      rw [miller_square,show ∀ x : Int, x*x = x^2 from fun x => by rw [Int.pow_succ, Int.pow_one]] at h
      have roots := hp.roots _ h
      rw [neg] at roots
      unfold millerValue at roots
      rw [Int.emod_emod] at roots
      exact roots.elim (ih (by omega)) (fun he => Or.inr ⟨j,by omega,he⟩)
  obtain ⟨pos,_,_,fac⟩ := tonelli_factor hp
  have lt : (p-1).trailingZeros-1 < (p-1).trailingZeros := by omega
  have ne : jacobiSymbol a p ≠ 0 := by
    intro hz
    have := hp.zero a hz
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at this
    omega
  have := jacobi_range a p
  by_cases one : jacobiSymbol a p = 1
  · apply descend _ lt
    unfold millerValue
    rw [fac,hp.euler,one,Int.emod_eq_of_lt (by decide) hp.large]
  refine Or.inr ⟨_,lt,?_⟩
  unfold millerValue
  rw [fac,hp.euler,show jacobiSymbol a p = -1 by omega,neg]

theorem millerResult.accept {p : Int} {force result : Bool} {count : Nat}
    (h : millerResult p force count result) (hp : OddPrime p) : result = true := by
  cases result with
  | true => rfl
  | false =>
    simp only [millerResult, Bool.false_eq_true, ite_false] at h
    obtain ⟨_,_,_,_,⟨lo,hi,_⟩,fail⟩ := h
    exact (fail (hp.residues.strongPass lo hi)).elim

end Perennial.math.big
