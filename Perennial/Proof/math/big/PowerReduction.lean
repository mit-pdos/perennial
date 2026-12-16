/- Reduction of the exponent for powers of two in nat.expNNWindowed. -/
module

public import Perennial.Proof.math.big.MontgomeryPower

@[expose] public section

namespace Perennial.math.big

theorem even_power (x : Int) (y : List w64) (u : w64) (hx : x % 2 = 0)
    (hy : natNormalized y) (hl : 1 < y.length) :
    x^(natValue y).toNat % 2^u.toNat = 0 := by
  have ht := natValue_lt_word y hy
  have hu := u.isLt
  have h : u.toNat ≤ (natValue y).toNat := by omega
  refine Int.emod_eq_zero_of_dvd ?_
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hx
  refine ⟨a^u.toNat * x^((natValue y).toNat - u.toNat), ?_⟩
  conv => lhs; rw [← Nat.add_sub_of_le h, Int.pow_add]
  rw [← Int.mul_assoc, ← Int.mul_pow, ← ha]

theorem odd_power_period (x : Int) (hx : x % 2 = 1) (k : Nat) :
    ∃ a : Int, x^(2^k) = 1 + 2^(k+1)*a := by
  induction k with
  | zero =>
    refine ⟨x/2, ?_⟩
    have := Int.emod_add_mul_ediv x 2
    simp [Int.pow_one]; omega
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 2^k * a * a, ?_⟩
    rw [Nat.pow_succ, Int.pow_mul, ha, Int.pow_succ, Int.pow_succ, Int.pow_succ]
    grind

theorem reduce_odd_power (x : Int) (hx : x % 2 = 1) (k y : Nat) :
    x^y % 2^(k+1) = x^(y % 2^k) % 2^(k+1) := by
  obtain ⟨a, ha⟩ := odd_power_period x hx k
  have hp : x^(2^k) % 2^(k+1) = 1 % 2^(k+1) := by
    rw [ha, Int.add_mul_emod_self_left]
  conv => lhs; rw [← Nat.mod_add_div y (2^k), Int.pow_add, Int.pow_mul, Int.mul_emod,
    pow_congr_mod hp, ← Int.mul_emod, Int.one_pow, Int.mul_one]

def reducedWords (ys : List w64) (k : Nat) (mask : w64) : List w64 :=
  if h : k < ys.length then (ys.take (k+1)).set k (ys[k] &&& mask) else ys

theorem reducedWords_length (ys : List w64) (k : Nat) (mask : w64) :
    (reducedWords ys k mask).length = Min.min ys.length (k+1) := by
  unfold reducedWords
  split <;> (try simp) <;> omega

theorem reducedWords_read (ys : List w64) (k : Nat) (mask : w64) (i : Nat)
    (hi : i < (reducedWords ys k mask).length) (hl : i < ys.length) :
    (reducedWords ys k mask)[i] = if i = k then ys[i] &&& mask else ys[i] := by
  unfold reducedWords at *
  split at * <;> rename_i h
  · rw [List.getElem_set]
    split <;> simp_all [eq_comm]
  rw [ite_eq_right (by omega)]

theorem reducedWords_mod (ys : List w64) (n k : Nat) (mask : w64)
    (hn : 0 < n) (hk : k = (n-1)/64)
    (hm : mask = if n%64 = 0 then ~~~(W64 0) else (W64 1 <<< W64 (n%64)) - W64 1) :
    natValue (reducedWords ys k mask) = natValue ys % 2^n := by
  unfold reducedWords
  split <;> rename_i h
  · subst mask
    split <;> rename_i he
    · have ht : k < (ys.take (k+1)).length := by simp; omega
      have hw : ys[k] &&& ~~~(W64 0) = (ys.take (k+1))[k] := by
        rw [List.getElem_take]
        exact BitVec.and_allOnes
      rw [hw, List.set_getElem_self, take_mod _ _ h, show n = 64*(k+1) by omega, Int.pow_mul]
      rfl
    have hs : (W64 (n%64)).toNat = n%64 := by word
    rw [mask_mod _ _ _ h (by omega), show 64*k + (W64 (n%64)).toNat = n by omega]
  have ht := natValue_lt_radix ys
  rw [Int.emod_eq_of_lt (natValue_nonneg ys) (Int.lt_of_lt_of_le ht ?_)]
  change (2^64 : Int)^ys.length ≤ _
  rw [← Int.pow_mul]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show 64*ys.length ≤ n by omega)

end Perennial.math.big
