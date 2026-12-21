/- Complementing a zero-padded magnitude for subtraction modulo a power of two. -/
module

public import Perennial.Proof.math.big.Truncation

@[expose] public section

namespace Perennial.math.big

theorem bit_length_fits {x : Int} (hx : 0 ≤ x) (r n : w64)
    (hr : sint.Z r = if x = 0 then 0 else (x.toNat.log2 : Int) + 1) :
    uint.Z r ≤ uint.Z n ↔ x < 2^n.toNat := by
  by_cases h : x = 0
  · rw [ite_eq_left h] at hr
    have : 0 < (2 : Int)^n.toNat := Int.pow_pos (by decide)
    word
  rw [ite_eq_right h] at hr
  have he : (x.toNat : Int) = x := by omega
  have hg : (x.toNat : Int) < 2^n.toNat ↔ x.toNat.log2 < n.toNat := by
    norm_cast
    exact (Nat.log2_lt (by omega)).symm
  rw [he] at hg
  rw [hg]
  word

theorem complement_step (xs ys : List w64) (i : Nat) (hi : i < xs.length)
    (hl : ys.length = xs.length) (ht : ∀ j, i ≤ j → ys[j]? = xs[j]?)
    (he : natValue (ys.take i) + natValue (xs.take i) + 1 = radix i) :
    let vs := ys.set i (~~~xs[i])
    (∀ j, i+1 ≤ j → vs[j]? = xs[j]?) ∧
      natValue (vs.take (i+1)) + natValue (xs.take (i+1)) + 1 = radix (i+1) := by
  constructor
  · intro j hj
    rw [List.getElem?_set_ne (by omega), ht j (by omega)]
  rw [natValue_store_step _ _ _ (by omega), natValue_take_step _ _ _ (List.getElem?_eq_getElem hi),
    radix_succ]
  have hw : uint.Z (~~~xs[i]) = 2^64 - 1 - uint.Z xs[i] := by
    have := xs[i].isLt
    simp only [uint.Z, BitVec.toNat_not]
    omega
  rw [hw]
  grind

theorem complement_result {a b c : Int} {n w : Nat} (ha : 0 ≤ a) (hb : b < 2^n)
    (lt : a < b) (hlen : n ≤ 64*w) (h : c + (b-a) + 1 = radix w) :
    c % 2^n + 1 = (a-b) % 2^n := by
  have hd : (2 : Int)^n ∣ radix w := by
    refine ⟨2^(64*w-n), ?_⟩
    rw [← Int.pow_add, Nat.add_sub_of_le hlen, Int.pow_mul]; rfl
  have h1 : c % 2^n = (2^n + (a-b) - 1) % 2^n := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [show c - (2^n + (a-b) - 1) = radix w - 2^n by omega]
    exact Int.dvd_iff_emod_eq_zero.mp (Int.dvd_sub hd (Int.dvd_refl _))
  rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]
  have h2 : (2^n + (a-b)) % 2^n = (a-b) % 2^n := by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    rw [Int.add_sub_cancel, Int.emod_self]
  rw [← h2]
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

end Perennial.math.big
