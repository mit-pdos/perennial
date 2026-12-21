/- Newton iteration for the low-word inverse used by Montgomery multiplication. -/
module

public import Perennial.Proof.math.big.Montgomery

@[expose] public section

namespace Perennial.math.big

structure LowInverse (m : Int) (i k t : w64) : Prop where
  index : i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 4 ∨ i.toNat = 8 ∨
    i.toNat = 16 ∨ i.toNat = 32 ∨ i.toNat = 64
  power : (2 : Int)^i.toNat ∣ uint.Z t
  relation : (2 : Int)^64 ∣ m * uint.Z k + uint.Z t * uint.Z t - 1

namespace LowInverse

theorem start (w : w64) (ws : List w64) (h : uint.Z w % 2 = 1) :
    LowInverse (natValue (w :: ws)) (W64 1) (W64 2 - w) (w - W64 1) := by
  have ht : uint.Z (w - W64 1) = uint.Z w - 1 := by word
  constructor
  · decide
  · rw [ht, show (W64 1).toNat = 1 by rfl, Int.pow_one]
    exact ⟨uint.Z w / 2, by omega⟩
  rw [ht, natValue]
  by_cases h1 : uint.Z w = 1
  · rw [show uint.Z (W64 2 - w) = 1 by word, h1]
    exact ⟨natValue ws, by grind⟩
  have hk : uint.Z (W64 2 - w) = 2 - uint.Z w + 2^64 := by word
  refine ⟨uint.Z w + natValue ws * uint.Z (W64 2 - w), ?_⟩
  grind

variable {m : Int} {i k t : w64}

theorem step (s : LowInverse m i k t) (hi : i.toNat < 64) :
    LowInverse m (i <<< W64 1) (k*(t*t + W64 1)) (t*t) := by
  have he : (i <<< W64 1).toNat = i.toNat + i.toNat := by
    change (i <<< (1 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hd : i.toNat ≤ 32 := by have := s.index; omega
  obtain ⟨a, ha⟩ := s.relation
  obtain ⟨b, hb⟩ := s.power
  have hp := split_product t t
  let q := uint.Z (W64 (uint.Z t * uint.Z t / 2^64))
  change uint.Z (t*t) + 2^64*q = _ at hp
  constructor
  · have := s.index
    rw [he]; omega
  · rw [he]
    have h1 : (2 : Int)^(i.toNat+i.toNat) ∣ 2^64 := by
      refine ⟨2^(64-(i.toNat+i.toNat)), ?_⟩
      rw [← Int.pow_add, Nat.add_sub_of_le (by omega)]
    have h2 : (2 : Int)^(i.toNat+i.toNat) ∣ uint.Z t * uint.Z t :=
      ⟨b*b, by rw [Int.pow_add, hb]; grind⟩
    rw [show uint.Z (t*t) = uint.Z t * uint.Z t - 2^64*q by omega]
    exact Int.dvd_sub h2 (Int.dvd_mul_of_dvd_left h1)
  have hk := split_product k (t*t + W64 1)
  let r := uint.Z (W64 (uint.Z k * uint.Z (t*t + W64 1) / 2^64))
  change uint.Z (k*(t*t + W64 1)) + 2^64*r = _ at hk
  have ht : uint.Z (t*t + W64 1) = uint.Z (t*t) + 1 ∨
      uint.Z (t*t + W64 1) = uint.Z (t*t) + 1 - 2^64 := by word
  rcases ht with ht | ht
  · refine ⟨(a-q) * (uint.Z (t*t)+1) - m*r, ?_⟩
    grind
  refine ⟨(a-q) * (uint.Z (t*t)+1) - m*r - m*uint.Z k, ?_⟩
  grind

theorem finish (s : LowInverse m i k t) (hi : 64 ≤ i.toNat) :
    (2 : Int)^64 ∣ m * uint.Z (-k) + 1 := by
  have h := s.index
  have he := s.power
  rw [show i.toNat = 64 by omega] at he
  obtain ⟨b, hb⟩ := he
  obtain ⟨a, ha⟩ := s.relation
  have hk : uint.Z (-k) = -uint.Z k ∨ uint.Z (-k) = 2^64 - uint.Z k := by word
  rcases hk with hk | hk
  · exact ⟨b*uint.Z t - a, by grind⟩
  exact ⟨b*uint.Z t - a + m, by grind⟩

end LowInverse


/-- Congruence in Montgomery form. The represented number may already have
been reduced, and the stored value need not be the least representative. -/
def MontRep (m : Int) (n : Nat) (x u : Int) : Prop := m ∣ u - radix n * x

namespace MontRep

variable {m x y u v z : Int} {k : w64} {n : Nat}

theorem cancel (hk : (2 : Int)^64 ∣ m * uint.Z k + 1) (h : m ∣ radix n * z) :
    m ∣ z := by
  induction n generalizing z with
  | zero => simpa [radix] using h
  | succ n ih =>
    rw [radix_succ, Int.mul_assoc] at h
    obtain ⟨a, ha⟩ := ih h
    obtain ⟨b, hb⟩ := hk
    exact ⟨a*b - uint.Z k * z, by grind⟩

theorem encode (hk : (2 : Int)^64 ∣ m * uint.Z k + 1)
    (h : m ∣ radix n * z - x * v) (hv : m ∣ v - radix n * radix n) :
    MontRep m n x z := by
  apply cancel (n := n) hk
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hv
  exact ⟨a+x*b, by grind⟩

theorem mul (hk : (2 : Int)^64 ∣ m * uint.Z k + 1)
    (hx : MontRep m n x u) (hy : MontRep m n y v) (h : m ∣ radix n * z - u * v) :
    MontRep m n (x*y) z := by
  apply cancel (n := n) hk
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hx
  obtain ⟨c, hc⟩ := hy
  exact ⟨a + b*v + c*radix n*x, by grind⟩

theorem decode (hk : (2 : Int)^64 ∣ m * uint.Z k + 1)
    (hx : MontRep m n x u) (h : m ∣ radix n * z - u * 1) :
    z % m = x % m := by
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.dvd_iff_emod_eq_zero.mp
  apply cancel (n := n) hk
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hx
  exact ⟨a+b, by grind⟩

end MontRep

end Perennial.math.big
