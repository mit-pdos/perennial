/- A binomial expansion for shifts of an integer sequence. -/
module

public import Perennial.Proof.math.big.Binomial
public import Perennial.Proof.math.big.EulerCriterion

@[expose] public section

namespace Perennial.math.big

theorem OddPrime.divides_choose {p : Int} (hp : OddPrime p) (k : Nat)
    (lo : 0 < k) (hi : k < p.toNat) : p ∣ (choose p.toNat k : Int) := by
  have large := hp.large
  induction k with
  | zero => omega
  | succ k ih =>
    have eq := congrArg Int.ofNat (choose_step p.toNat k (by omega))
    simp only [Int.ofNat_eq_natCast,Int.natCast_mul,Int.ofNat_sub (show k ≤ p.toNat by omega),
      Int.toNat_of_nonneg (show 0 ≤ p by omega)] at eq
    have ne : ¬p ∣ ((k+1:Nat):Int) := by
      intro d; have := Int.le_of_dvd (by omega) d; omega
    apply Gauss.cancel_prime hp ne
    rw [Int.mul_comm,eq]
    by_cases zero : k = 0
    · subst k; simp [choose]
    exact Int.dvd_mul_of_dvd_left (ih (by omega) (by omega))

namespace Pascal

def step (w : Int) (f : Nat → Int) (j : Nat) := w*f j + 2*f (j+1)

def iterate (w : Int) : Nat → (Nat → Int) → Int
  | 0,f => f 0
  | n+1,f => iterate w n (step w f)

def total (w : Int) (n : Nat) (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k+1 => total w n f k + choose n k * w^(n-k) * 2^k * f k

theorem telescope (w : Int) (n : Nat) (f : Nat → Int) (k : Nat) (hi : k ≤ n+1) :
    total w (n+1) f (k+1) = total w n (step w f) k + choose n k * w^(n+1-k) * 2^k * f k := by
  induction k with
  | zero => simp [total,choose]
  | succ k ih =>
    rw [total,ih (by omega),total,choose,Int.natCast_add,
      show n+1-k = (n-k)+1 by omega,Nat.succ_sub_succ_eq_sub,Int.pow_succ w,Int.pow_succ]
    unfold step; grind

theorem expand (w : Int) (n : Nat) (f : Nat → Int) :
    iterate w n f = total w n f (n+1) := by
  induction n generalizing f with
  | zero => simp [iterate,total,choose]
  | succ n ih =>
    rw [iterate,ih,telescope w n f (n+1) (by omega),choose_above _ _ (by omega)]
    simp

theorem middle {p : Int} (hp : OddPrime p) (w : Int) (f : Nat → Int)
    (k : Nat) (hi : k < p.toNat) : total w p.toNat f (k+1) % p = w^p.toNat * f 0 % p := by
  induction k with
  | zero => simp [total,choose]
  | succ k ih =>
    obtain ⟨q,e⟩ := hp.divides_choose _ (Nat.zero_lt_succ _) hi
    rw [total,e,Int.mul_assoc p,Int.mul_assoc p,Int.mul_assoc p,Int.add_mul_emod_self_left,ih (by omega)]

theorem endpoints {p : Int} (hp : OddPrime p) (w : Int) (f : Nat → Int) :
    iterate w p.toNat f % p = (w^p.toNat * f 0 + 2^p.toNat * f p.toNat) % p := by
  have large := hp.large
  have eq := middle hp w f (p.toNat-1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at eq
  rw [expand,total,choose_self,Int.natCast_one,Int.one_mul,Nat.sub_self,Int.pow_zero,
    Int.one_mul,Int.add_emod,eq,← Int.add_emod]

theorem iterate_scale (w c : Int) (n : Nat) (f : Nat → Int) :
    iterate w n (fun i => c * f i) = c * iterate w n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [iterate,iterate,show step w (fun i => c * f i) = fun i => c * step w f i by
      funext i; unfold step; grind,ih]

theorem eigen (w d : Int) (f : Nat → Int) (e : step w (step w f) = fun i => d * f i)
    (n : Nat) : iterate w (2*n+1) f = d^n * step w f 0 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,iterate,iterate,e,iterate_scale,ih,Int.pow_succ']
    grind

end Pascal

theorem OddPrime.fermat {p : Int} (hp : OddPrime p) (x : Int) :
    x^p.toNat % p = x % p := by
  have large := hp.large
  have odd := hp.odd
  rw [show p.toNat = ((p-1)/2).toNat * 2 + 1 by omega,Int.pow_succ,Int.pow_mul,Int.mul_emod,
    pow_congr_mod (hp.residues.euler x)]
  by_cases z : jacobiSymbol x p = 0
  · rw [hp.residues.zero x z,Int.mul_zero,Int.zero_emod]
  have := jacobi_range x p
  have sq : jacobiSymbol x p ^ 2 = 1 := by
    have : jacobiSymbol x p = 1 ∨ jacobiSymbol x p = -1 := by omega
    rcases this with e|e <;> rw [e] <;> decide
  rw [sq,← Int.mul_emod,Int.one_mul]

theorem OddPrime.shift {p : Int} (hp : OddPrime p) (w : Int) (f : Nat → Int) :
    Pascal.iterate w p.toNat f % p = (w * f 0 + 2 * f p.toNat) % p := by
  rw [Pascal.endpoints hp,Int.add_emod,Int.mul_emod,hp.fermat,← Int.mul_emod,
    Int.mul_emod (2^p.toNat),hp.fermat,← Int.mul_emod,← Int.add_emod]

end Perennial.math.big
