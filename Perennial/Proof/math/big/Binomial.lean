/- Pascal's recurrence and the exact divisions in Int.Binomial. -/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_above (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih k (by omega), ih (k+1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, choose_above n (n+1) (by omega)]

theorem choose_symm (n k : Nat) (h : k ≤ n) : choose n (n-k) = choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst k; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose_self, choose]
    | succ k =>
      by_cases he : k = n
      · subst k; rw [Nat.sub_self, choose_self, choose]
      rw [show n+1-(k+1) = n-(k+1)+1 by omega, choose, choose, ih (k+1) (by omega),
        show n-(k+1)+1 = n-k by omega, ih k (by omega), Nat.add_comm]

theorem choose_step (n k : Nat) (h : k < n) :
    choose n (k+1) * (k+1) = choose n k * (n-k) := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [choose, choose, choose, Nat.mul_one, Nat.one_mul]
      by_cases hn : n = 0
      · subst n; rfl
      have h0 := ih 0 (by omega)
      simp only [choose, Nat.sub_zero, Nat.one_mul] at h0
      omega
    | succ k =>
      by_cases he : k+1 = n
      · rw [he, choose_self, ← choose_symm (n+1) n (by omega),
          show n+1-n = 1 by omega, choose, choose, Nat.mul_one, Nat.one_mul]
        have h0 := ih 0 (by omega)
        simp only [choose, Nat.sub_zero, Nat.one_mul] at h0
        omega
      have ha := ih k (by omega)
      have hb := ih (k+1) (by omega)
      rw [choose, choose, Nat.add_mul, hb, Nat.add_mul, Nat.succ_sub_succ_eq_sub, ← ha,
        show n-k = n-(k+1)+1 by omega]
      simp only [Nat.mul_add, Nat.mul_one]
      omega

theorem choose_quotient (n k : Nat) (h : k < n) :
    ((choose n k : Int) * (n - (k : Int))).tdiv (k+1) = choose n (k+1) := by
  rw [Int.tdiv_eq_ediv_of_nonneg (Int.mul_nonneg (by omega) (by omega))]
  apply Int.ediv_eq_of_eq_mul_left (by omega)
  have he := congrArg Int.ofNat (choose_step n k h)
  simpa only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add, Int.natCast_one,
    Int.ofNat_sub (Nat.le_of_lt h)] using he.symm

/-- For nonnegative arguments this is Pascal's triangle. If k ≤ n and
k is negative, the Go loop performs no iterations. -/
def binomial (n k : Int) : Int :=
  if n < k then 0 else choose n.toNat k.toNat

theorem reduce_binomial (n k : w64) (h : sint.Z k ≤ sint.Z n)
    (hk : sint.Z (n-k) < sint.Z k) :
    (sint.Z (n-k)).toNat ≤ (sint.Z n).toNat ∧
    choose (sint.Z n).toNat (sint.Z (n-k)).toNat = choose (sint.Z n).toNat (sint.Z k).toNat := by
  by_cases hn : 0 ≤ sint.Z k
  · have he : sint.Z (n-k) = sint.Z n - sint.Z k := by word
    constructor
    · omega
    rw [show (sint.Z (n-k)).toNat = (sint.Z n).toNat - (sint.Z k).toNat by omega]
    exact choose_symm _ _ (by omega)
  simp only [show (sint.Z (n-k)).toNat = 0 by omega, show (sint.Z k).toNat = 0 by omega]
  exact ⟨Nat.zero_le _, trivial⟩

end Perennial.math.big
