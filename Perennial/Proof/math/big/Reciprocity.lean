/- Quadratic reciprocity by counting the lattice points on each side
of the diagonal in the rectangle of half residues. -/
module

public import Perennial.Proof.math.big.GaussProduct

@[expose] public section

namespace Perennial.math.big.Gauss

variable {a b : Int}

theorem odd_parity (i : Int) (ao : a%2 = 1) (bo : b%2 = 1) :
    parity b (a*i%b) * signPow (fold b (a*i%b)) = signPow (a*i/b) * signPow i := by
  have ha : a*i%2 = i%2 := by rw [Int.mul_emod,ao,Int.one_mul,Int.emod_emod]
  have eq := congrArg (fun z : Int => z%2) (Int.emod_add_mul_ediv (a*i) b)
  rw [ha,Int.add_emod,Int.mul_emod b,bo,Int.one_mul,Int.emod_emod] at eq
  unfold parity fold signPow
  repeat' split
  all_goals omega

theorem floors (h : cancels a b) (hb : 0 < b) (ao : a%2 = 1) (bo : b%2 = 1) :
    symbol a b = prod (reps b) (fun i => signPow (a*i/b)) := by
  have eq : symbol a b * prod (reps b) signPow =
      prod (reps b) (fun i => signPow (a*i/b)) * prod (reps b) signPow := by
    conv => lhs; rw [symbol,← prod_fold h hb signPow,← prod_mul]
    rw [← prod_mul]
    exact prod_congr fun i _ => odd_parity i ao bo
  have he := congrArg (fun z => z * prod (reps b) signPow) eq
  rw [Int.mul_assoc,Int.mul_assoc (prod _ _),prod_sign_sq,Int.mul_one,Int.mul_one] at he
  exact he

theorem rectangle (h : cancels a b) (ha : 0 < a) (hb : 0 < b)
    (ao : a%2 = 1) (bo : b%2 = 1) :
    symbol a b = prod (reps b) (fun i => prod (reps a) (fun j => if b*j ≤ a*i then -1 else 1)) := by
  rw [floors h hb ao bo]
  apply prod_congr
  intro i hi
  rw [mem hb] at hi
  have lo := Int.ediv_nonneg (Int.mul_nonneg (Int.le_of_lt ha) (by omega : 0 ≤ i)) (Int.le_of_lt hb)
  have bound := Int.mul_le_of_le_ediv hb (Int.le_refl (a*i/b))
  have strict := Int.mul_lt_mul_of_pos_left (show 2*i < b by omega) ha
  have le : a*i/b ≤ a/2 := by
    have aux : (2*(a*i/b))*b < a*b := by grind
    have := Int.lt_of_mul_lt_mul_right aux (Int.le_of_lt hb)
    omega
  rw [← prod_prefix a _ lo le]
  apply prod_congr
  intro j _
  simp only [Int.le_ediv_iff_mul_le hb,Int.mul_comm j b]

theorem exchange (h : cancels a b) (ha : 0 < a) (hb : 0 < b)
    (ao : a%2 = 1) (bo : b%2 = 1) :
    symbol a b = reciprocity b a * symbol b a := by
  rw [rectangle h ha hb ao bo,rectangle (h.flip hb) hb ha bo ao,
    prod_swap (reps a) (reps b)]
  have parityEq : reciprocity b a = prod (reps b) (fun _ => prod (reps a) (fun _ => -1)) := by
    simp only [prod_const,reps,List.length_map,List.length_range' ]
    rw [← Int.pow_mul,← sign_nat,
      Int.natCast_mul,Int.toNat_of_nonneg (show 0 ≤ a/2 by omega),Int.toNat_of_nonneg (show 0 ≤ b/2 by omega)]
    unfold signPow reciprocity
    rw [Int.mul_emod]
    have aa : a/2%2 = 0 ∨ a/2%2 = 1 := by omega
    have bb : b/2%2 = 0 ∨ b/2%2 = 1 := by omega
    rcases aa with aa|aa <;> rcases bb with bb|bb <;> rw [aa,bb] <;> split <;> split <;> omega
  rw [parityEq,← prod_mul]
  apply prod_congr
  intro i hi
  rw [← prod_mul]
  apply prod_congr
  intro j _
  have ne : a*i ≠ b*j := by
    intro eq
    have := residue h hb hi
    rw [eq,Int.mul_emod_right] at this; omega
  split <;> split <;> omega

theorem powers (k : Nat) (c : Int) (h : cancels (2^k*c) b) (hb : 0 < b) (bo : b%2 = 1) :
    symbol (2^k*c) b = jacobiTwo b k * symbol c b := by
  have sign : jacobiTwo b k = symbol 2 b ^ k := by
    rw [two hb bo]
    unfold jacobiTwo
    by_cases hit : b%8 = 3 ∨ b%8 = 5
    · rw [ite_eq_left hit]
      rw [← sign_nat,signPow]
      have : (k:Int)%2 = 0 ∨ (k:Int)%2 = 1 := by omega
      split <;> split <;> omega
    rw [ite_eq_right hit,Int.one_pow,ite_eq_right (fun h => hit h.2)]
  rw [sign]
  clear sign
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ',Int.mul_assoc] at h ⊢
    have h2 := h.factor
    rw [Int.mul_comm] at h
    rw [symbol_mul h.factor h2 hb bo,ih h.factor,Int.pow_succ',Int.mul_assoc]

theorem jacobi (a b : Int) (h : cancels a b) (hb : 0 < b) (bo : b%2 = 1) :
    jacobiPositive a b = symbol a b := by
  by_cases unit : b = 1
  · subst b
    rw [jacobiPositive,ite_eq_left rfl]
    simp [symbol,reps,prod]
  let r := a%b
  have nz : r ≠ 0 := by
    intro e
    have d := h 1 (by rw [Int.mul_one]; exact Int.dvd_of_emod_eq_zero e)
    have := Int.le_of_dvd (by decide : (0:Int)<1) d
    omega
  have pos : 0 < r := by
    have lo : 0 ≤ r := Int.emod_nonneg _ (Int.ne_of_gt hb)
    omega
  have upper : r < b := Int.emod_lt_of_pos _ hb
  have fac : r = 2^r.trailingZeros * oddPart r := by
    rw [oddPart,Int.shiftRight_eq_div_pow]
    push_cast
    exact (Int.mul_ediv_cancel' (Int.two_pow_trailingZeros_dvd nz)).symm
  obtain ⟨op,le,odd⟩ := oddPart_bounds r pos
  have div : cancels (2^r.trailingZeros * oddPart r) b := fac ▸ h.reduce
  have cop : cancels (oddPart r) b := by rw [Int.mul_comm] at div; exact div.factor
  have recEq := jacobi b (oddPart r) (cop.flip hb) op odd
  have red := jacobi_reduction a b 1 (by omega) nz
  rw [Int.one_mul,Int.one_mul,recEq] at red
  conv => rhs; rw [← symbol_mod a b]; change symbol r b; rw [fac,powers _ _ div hb bo,exchange cop op hb odd bo]
  rw [red,Int.mul_assoc]
termination_by b.toNat
decreasing_by
  change (oddPart r).toNat < b.toNat
  omega

end Perennial.math.big.Gauss
