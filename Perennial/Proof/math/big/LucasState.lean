/- The Lucas sequence with parameters P and Q = 1. -/
module

public import Perennial.Proof.math.big.TonelliState
public import Perennial.Proof.math.big.Newton

@[expose] public section

namespace Perennial.math.big

def lucasV (p : Int) : Nat → Int
  | 0 => 2
  | 1 => p
  | k+2 => p * lucasV p (k+1) - lucasV p k

theorem lucas_norm (p : Int) (k : Nat) :
    lucasV p k * lucasV p k + lucasV p (k+1) * lucasV p (k+1) -
      p * lucasV p k * lucasV p (k+1) = 4 - p*p := by
  induction k with
  | zero => simp [lucasV]; grind
  | succ k ih => rw [show lucasV p (k+2) = p * lucasV p (k+1) - lucasV p k by rfl]; grind

theorem lucas_double (p : Int) (k : Nat) :
    lucasV p (2*k) = lucasV p k * lucasV p k - 2 ∧
    lucasV p (2*k+1) = lucasV p k * lucasV p (k+1) - p ∧
    lucasV p (2*k+2) = lucasV p (k+1) * lucasV p (k+1) - 2 := by
  induction k with
  | zero => simp [lucasV]; grind
  | succ k ih =>
    obtain ⟨_,odd,even⟩ := ih
    rw [Nat.mul_succ]
    refine ⟨even,?_⟩
    have next : lucasV p (2*k+2+1) = lucasV p (k+1) * lucasV p (k+2) - p := by
      rw [show 2*k+2+1 = 2*k+1+2 by omega, lucasV, odd, even, show lucasV p (k+2) = p * lucasV p (k+1) - lucasV p k by rfl]
      grind
    refine ⟨next,?_⟩
    rw [lucasV, next, even, show lucasV p (k+2) = p * lucasV p (k+1) - lucasV p k by rfl]
    have := lucas_norm p k
    grind

theorem lucas_even (n p : Int) (k : Nat) :
    (lucasV p k % n * (lucasV p k % n) + (n-2)) % n = lucasV p (2*k) % n := by
  rw [(lucas_double p k).1,
    show ∀ x : Int, x + (n-2) = x-2+n from fun _ => by omega, Int.add_emod_right, Int.sub_emod, ← Int.mul_emod, ← Int.sub_emod]

theorem lucas_odd (n p : Int) (k : Nat) :
    (lucasV p k % n * (lucasV p (k+1) % n) + n - p) % n = lucasV p (2*k+1) % n := by
  rw [(lucas_double p k).2.1,
    show ∀ x : Int, x + n - p = x-p+n from fun _ => by omega, Int.add_emod_right, Int.sub_emod, ← Int.mul_emod, ← Int.sub_emod]

def lucasFirst (n p : Int) : Prop :=
  3 ≤ p ∧ ∀ q, 3 ≤ q → q < p → jacobiSymbol (q*q-4) n = 1 ∧
    (q = 40 → floorRoot n * floorRoot n ≠ n)

def lucasSearchBound (n : Int) : Prop :=
  ∃ q, 3 ≤ q ∧ q ≤ 10000 ∧ (jacobiSymbol (q*q-4) n ≠ 1 ∨
    (q = 40 ∧ floorRoot n * floorRoot n = n))

theorem lucas_stop {n : Int} (hn : 5 ≤ n) : jacobiSymbol ((n-2)*(n-2)-4) n = 0 := by
  unfold jacobiSymbol
  rw [ite_eq_right (by omega),Int.one_mul,show (n.natAbs : Int) = n by omega]
  apply jacobi_multiple _ _ (by omega)
  rw [show (n-2)*(n-2)-4 = (n-4)*n by grind,Int.mul_emod_left]

theorem lucasFirst.le {n p : Int} (h : lucasFirst n p) (hn : 5 ≤ n) : p ≤ n-2 := by
  apply Int.le_of_not_gt
  intro gt
  have one := (h.2 (n-2) (by omega) gt).1
  rw [lucas_stop hn] at one
  contradiction

theorem lucasFirst.bound {n p : Int} (h : lucasFirst n p) (hb : lucasSearchBound n)
    (hn : 5 ≤ n) : p ≤ 10000 ∧ p ≤ n-2 := by
  constructor
  · obtain ⟨q,lo,hi,stop⟩ := hb
    apply Int.le_of_not_gt
    intro gt
    obtain ⟨one,ns⟩ := h.2 q lo (by omega)
    grind
  exact h.le hn

def lucasIndex (n : Int) (t : Nat) : Nat := (oddPart (n+1)).toNat * 2^t

def lucasTerm (n p : Int) (t : Nat) := lucasV p (lucasIndex n t) % n

def lucasInitial (n p : Int) : Prop :=
  let s := lucasIndex n 0
  (lucasTerm n p 0 = 2 ∨ lucasTerm n p 0 = n-2) ∧
    (p * lucasV p s) % n = (2 * lucasV p (s+1)) % n

def lucasPass (n p : Int) : Prop :=
  lucasInitial n p ∨ ∃ t < (n+1).trailingZeros - 1, lucasTerm n p t = 0

theorem lucasTerm.next (n p : Int) (t : Nat) :
    lucasTerm n p (t+1) = (lucasTerm n p t * lucasTerm n p t - 2) % n := by
  have idx : lucasIndex n (t+1) = 2 * lucasIndex n t := by
    unfold lucasIndex; rw [Nat.pow_succ]; ac_rfl
  unfold lucasTerm
  rw [idx,(lucas_double p _).1,Int.sub_emod,Int.sub_emod (lucasV p _ % n * _),← Int.mul_emod]

theorem lucas_fixed {n p : Int} {t : Nat} (large : 2 < n) (two : lucasTerm n p t = 2)
    (first : ¬lucasInitial n p) (prev : ∀ j < t, lucasTerm n p j ≠ 0) : ¬lucasPass n p := by
  rintro (h | ⟨j,_,zero⟩)
  · exact first h
  by_cases lt : j < t
  · exact prev j lt zero
  have fixed : ∀ k, lucasTerm n p (t+k) = 2 := by
    intro k
    induction k with
    | zero => exact two
    | succ k ih =>
      rw [← Nat.add_assoc,lucasTerm.next,ih,Int.emod_eq_of_lt (by decide) (by omega)]
      decide
  have := fixed (j-t)
  rw [Nat.add_sub_of_le (by omega)] at this
  omega


def lucasPrefix (s : Int) (i : Nat) := s.toNat / 2^i

theorem lucasPrefix.step {s : Int} (nonneg : 0 ≤ s) (i : Nat) :
    lucasPrefix s i = 2 * lucasPrefix s (i+1) + (bitAt s i).toNat := by
  have e : (bitAt s i).toNat = s.toNat / 2^i % 2 := by
    rw [← Int.toNat_of_nonneg nonneg,bitAt]
    norm_cast
  rw [e]
  unfold lucasPrefix
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.div_add_mod]

theorem lucasPrefix.start {s : Int} {i : Nat} (h : s.toNat.log2 < i) :
    lucasPrefix s i = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Perennial.math.big
