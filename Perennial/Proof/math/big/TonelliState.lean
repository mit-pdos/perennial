/- Arithmetic invariants of the Tonelli-Shanks algorithm. -/
module

public import Perennial.Proof.math.big.JacobiSymbol
public import Perennial.Proof.math.big.RootFormulas
public import Perennial.Proof.math.big.BitUpdate

@[expose] public section

namespace Perennial.math.big

theorem writesBit_zero {i : Nat} {z : Int} (h : writesBit 0 i 1 z) : z = 2^i := by
  have pos : 0 ≤ z := by
    apply Int.le_of_not_gt; intro neg
    let k := i + (-z-1).toNat + 1
    have hk : (-z-1).toNat < 2^k := Nat.lt_trans (by unfold k; omega) Nat.lt_two_pow_self
    have he := bitAt_neg (-z) (by omega) k
    rw [Int.neg_neg, h k, ite_eq_right (show k ≠ i by unfold k; omega),
      ← Int.toNat_of_nonneg (show 0 ≤ -z-1 by omega), bitAt_nat, Nat.testBit_lt_two_pow hk] at he
    simp [bitAt] at he
  rw [← Int.toNat_of_nonneg pos, show (2:Int)^i = ↑((2:Nat)^i) by norm_cast]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro j
  have hw := h j
  rw [← Int.toNat_of_nonneg pos, bitAt_nat] at hw
  rw [Nat.testBit_two_pow]
  by_cases he : i = j
  · simp [he] at hw ⊢
    cases hbit : z.toNat.testBit j <;> simp [hbit] at *
  simp [he,Ne.symm he,bitAt] at hw ⊢
  exact hw

theorem jacobiPositive_range (a b : Int) : -1 ≤ jacobiPositive a b ∧ jacobiPositive a b ≤ 1 := by
  rw [jacobiPositive]
  split
  · omega
  split
  · dsimp only
    split
    · omega
    have ih := jacobiPositive_range b (oddPart (a%b))
    unfold jacobiTwo reciprocity
    split <;> split <;> simp only [Int.one_mul,Int.neg_mul] <;> omega
  omega
termination_by b.toNat
decreasing_by
  have := Int.emod_lt_of_pos a (show 0 < b by omega)
  have := Int.emod_nonneg a (show b ≠ 0 by omega)
  have := oddPart_bounds (a%b) (by omega)
  omega

theorem jacobi_range (x p : Int) : -1 ≤ jacobiSymbol x p ∧ jacobiSymbol x p ≤ 1 := by
  have := jacobiPositive_range x p.natAbs
  unfold jacobiSymbol
  split <;> simp only [Int.neg_one_mul, Int.one_mul] <;> omega

/-- Number-theoretic properties used by modular square roots. -/
structure ResidueLaws (p : Int) : Prop where
  large : 1 < p
  odd : p % 2 = 1
  euler : ∀ a, a^((p-1)/2).toNat % p = jacobiSymbol a p % p
  roots : ∀ a : Int, a^2 % p = 1 → a % p = 1 ∨ a % p = -1 % p
  two : p % 8 = 5 → jacobiSymbol 2 p = -1
  zero : ∀ a, jacobiSymbol a p = 0 → a%p = 0

structure TonelliState (p x y b g : Int) (r : Nat) : Prop where
  pos : 0 < r
  bound : r < 2^63
  yr : 0 ≤ y ∧ y < p
  br : 0 ≤ b ∧ b < p
  root : y^2 % p = x*b % p
  order : b^(2^(r-1)) % p = 1
  generator : g^(2^(r-1)) % p = -1 % p

theorem tonelli_factor {p : Int} (hp : ResidueLaws p) :
    let e := (p-1).trailingZeros
    let s := oddPart (p-1)
    0 < e ∧ 0 < s ∧ s%2 = 1 ∧ s.toNat * 2^(e-1) = ((p-1)/2).toNat := by
  have := hp.large
  have := hp.odd
  have t := oddPart_bounds (p-1) (by omega)
  have he : 0 < (p-1).trailingZeros := by
    by_cases h : (p-1).trailingZeros = 0
    · unfold oddPart at t; rw [h,Int.shiftRight_zero] at t; omega
    omega
  refine ⟨he,t.1,t.2.2,?_⟩
  have fac := Int.mul_ediv_cancel' (Int.two_pow_trailingZeros_dvd (show p-1 ≠ 0 by omega))
  have fac' : oddPart (p-1) * 2^((p-1).trailingZeros-1) * 2 = p-1 := by
    rw [Int.mul_assoc,← Int.pow_succ,show ((p-1).trailingZeros-1).succ = (p-1).trailingZeros by omega,Int.mul_comm]
    unfold oddPart; rw [Int.shiftRight_eq_div_pow]; push_cast; exact fac
  have eq : oddPart (p-1) * 2^((p-1).trailingZeros-1) = (p-1)/2 := by omega
  have eq' := congrArg Int.toNat eq
  rw [Int.toNat_mul (by omega) (Int.pow_nonneg (by decide)),Int.toNat_pow_of_nonneg (by decide)] at eq'
  exact eq'

theorem tonelli_start {p x n : Int} (hp : ResidueLaws p) (hx : jacobiSymbol x p = 1)
    (hn : jacobiSymbol n p = -1) (bound : (p-1).trailingZeros < 2^63) :
    let s := oddPart (p-1)
    TonelliState p x (x^((s+1)/2).toNat % p) (x^s.toNat % p) (n^s.toNat % p) (p-1).trailingZeros := by
  have large := hp.large
  have hpos : 0 < p := by omega
  have h1 := Int.emod_eq_of_lt (by decide : (0:Int) ≤ 1) large
  obtain ⟨he,hs,ho,eq⟩ := tonelli_factor hp
  dsimp only
  refine ⟨he,bound,⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hpos⟩,
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hpos⟩,?_,?_,?_⟩
  · rw [pow_congr_mod (Int.emod_emod _ _),← Int.pow_mul,
      show ((oddPart (p-1)+1)/2).toNat * 2 = (oddPart (p-1)).toNat + 1 by omega,
      Int.pow_succ,Int.mul_comm,Int.mul_emod x (_ % p),Int.emod_emod,← Int.mul_emod]
  · rw [pow_congr_mod (Int.emod_emod _ _),← Int.pow_mul,eq,hp.euler,hx,h1]
  rw [pow_congr_mod (Int.emod_emod _ _),← Int.pow_mul,eq,hp.euler,hn]

structure OrderSearch (p b t : Int) (r m : Nat) : Prop where
  bound : m < r
  value : t = b^(2^m) % p
  prev : 0 < m → b^(2^(m-1)) % p ≠ 1

namespace TonelliState

variable {p x y b g t : Int} {r m : Nat}

theorem first (h : TonelliState p x y b g r) : OrderSearch p b b r 0 := by
  refine ⟨h.pos,?_,by omega⟩
  simp [Int.pow_one,Int.emod_eq_of_lt h.br.1 h.br.2]

theorem next (h : TonelliState p x y b g r) (s : OrderSearch p b t r m) (ne : t ≠ 1) :
    OrderSearch p b (t*t%p) r (m+1) := by
  have lt : m < r-1 := by
    have := s.bound
    have hm : m ≠ r-1 := by intro he; apply ne; rw [s.value,he,h.order]
    omega
  refine ⟨by omega,?_,by simp [← s.value,ne]⟩
  rw [s.value,← Int.mul_emod,Nat.pow_succ,Int.pow_mul,Int.pow_succ,Int.pow_one]

theorem finish (h : TonelliState p x y b g r) (s : OrderSearch p b 1 r 0) :
    y^2 % p = x % p := by
  have eq := s.value.trans h.first.value.symm
  rw [h.root,← eq,Int.mul_one]

theorem step (h : TonelliState p x y b g r) (hp : ResidueLaws p) (s : OrderSearch p b 1 r m)
    (pos : 0 < m) :
    let a := g^(2^(r-m-1)) % p
    let g' := a*a % p
    TonelliState p x (y*a % p) (b*g' % p) g' m := by
  have lt := s.bound
  have large := hp.large
  have pp : 0 < p := by omega
  have split : b^(2^(m-1)) % p = -1 % p := by
    refine Or.resolve_left (hp.roots (b^(2^(m-1))) ?_) (s.prev pos)
    rw [← Int.pow_mul, ← Nat.pow_succ, show (m-1).succ = m by omega, ← s.value]
  let a := g^(2^(r-m-1)) % p
  have gen : (a*a%p)^(2^(m-1)) % p = -1 % p := by
    unfold a
    rw [← Int.mul_emod, pow_congr_mod (Int.emod_emod _ _),
      ← show (g^(2^(r-m-1)))^2 = g^(2^(r-m-1)) * g^(2^(r-m-1)) by rw [Int.pow_succ,Int.pow_one],
      ← Int.pow_mul,← Int.pow_mul,← Nat.mul_assoc,← Nat.pow_succ,← Nat.pow_add,
      show (r-m-1).succ+(m-1) = r-1 by omega, h.generator]
  refine ⟨pos,by have := h.bound; omega,
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pp⟩,
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pp⟩,?_,?_,gen⟩
  · change (y*a % p)^2 % p = x*(b*(a*a%p)%p)%p
    have reduce (u v : Int) : u*(v%p)%p = u*v%p := by
      rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod]
    rw [pow_congr_mod (Int.emod_emod _ _),Int.mul_pow, Int.mul_emod,h.root,← Int.mul_emod,
      reduce,← Int.mul_assoc,reduce,Int.pow_succ a,Int.pow_one]
  change (b*(a*a%p)%p)^(2^(m-1))%p = 1
  rw [pow_congr_mod (Int.emod_emod _ _), Int.mul_pow,Int.mul_emod,split,gen,← Int.mul_emod]
  exact Int.emod_eq_of_lt (by decide) large

end TonelliState

end Perennial.math.big
