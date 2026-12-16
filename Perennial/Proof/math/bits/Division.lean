/-
The base-2^32 quotient digit correction in bits.Div64.
-/
module

public import Perennial.Proof.math.bits.Shift

@[expose] public section

namespace Perennial.math.bits

theorem div_word (u d : w64) (hd : 0 < uint.Z d) :
    uint.Z u = uint.Z (u / d) * uint.Z d + uint.Z (u % d) ∧ uint.Z (u % d) < uint.Z d := by
  simp only [uint.Z, BitVec.toNat_udiv, BitVec.toNat_umod, Int.natCast_ediv, Int.natCast_emod]
  exact ⟨(Int.ediv_mul_add_emod _ _).symm, Int.emod_lt_of_pos _ hd⟩

theorem word_mul_mod (x y : w64) :
    uint.Z (x * y) = (uint.Z x * uint.Z y) % 2 ^ 64 := by
  simp only [uint.Z, BitVec.toNat_mul, Int.natCast_emod, Int.natCast_mul]
  rfl

theorem split_halves (x : w64) :
    uint.Z x = uint.Z (x >>> W64 32) * 2^32 + uint.Z (x &&& W64 4294967295) ∧
    uint.Z (x &&& W64 4294967295) < 2^32 := by
  have hm : (x &&& W64 4294967295).toNat = x.toNat % 2^32 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  have hs : (x >>> W64 32).toNat = x.toNat / 2^32 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold uint.Z
  rw [hm, hs]; omega

/-- Divide u times the base plus v by d, whose digits are a and b. -/
structure Digit (u v d a b : w64) : Prop where
  split : uint.Z d = uint.Z a * 2^32 + uint.Z b
  low : uint.Z b < 2^32
  high : 0 < uint.Z a
  fits : uint.Z u < uint.Z d
  next : uint.Z v < 2^32

/-- q is an upper estimate. r is the remainder with respect to the high
digit alone. The correction loop can stop as soon as r reaches the base. -/
def estimate (u v d a q r : w64) : Prop :=
  uint.Z u = uint.Z q * uint.Z a + uint.Z r ∧
  uint.Z u * 2^32 + uint.Z v < (uint.Z q + 1) * uint.Z d

def digitResult (u v d q : w64) : Prop :=
  uint.Z q < 2^32 ∧
  uint.Z u * 2^32 + uint.Z v = uint.Z q * uint.Z d + uint.Z (u * W64 4294967296 + v - q * d) ∧
  uint.Z (u * W64 4294967296 + v - q * d) < uint.Z d

namespace Digit
variable {u v d a b q r : w64} (h : Digit u v d a b)
include h

theorem start :
    estimate u v d a (u / a) (u - u / a * a) ∧ uint.Z (u - u / a * a) < 2^32 := by
  obtain ⟨hu, hr⟩ := div_word u a h.high
  have ha := h.split
  have hv := h.next
  have hq : 0 ≤ uint.Z (u / a) := Int.natCast_nonneg _
  have h₁ := Int.mul_nonneg hq (show 0 ≤ uint.Z a by word)
  have h₂ := Int.mul_nonneg (Int.add_nonneg hq (by decide : (0 : Int) ≤ 1)) (show 0 ≤ uint.Z b by word)
  have he : uint.Z (u - u / a * a) = uint.Z (u % a) := by
    have hm : uint.Z (u / a * a) = uint.Z (u / a) * uint.Z a := by
      have : uint.Z u < 2^64 := by word
      have : 0 ≤ uint.Z (u % a) := Int.natCast_nonneg _
      rw [word_mul_mod, Int.emod_eq_of_lt h₁ (by omega)]
    rw [← hm] at hu
    exact (show ∀ x y z : w64, uint.Z x = uint.Z y + uint.Z z → uint.Z (x-y) = uint.Z z by
      intro x y z hz; word) _ _ _ hu
  have hb : uint.Z a < 2^32 := by
    have : uint.Z d < 2^64 := by word
    have : 0 ≤ uint.Z b := by word
    omega
  rw [he]
  refine ⟨⟨by rw [he]; exact hu, ?_⟩, by omega⟩
  rw [ha, Int.mul_add, ← Int.mul_assoc, Int.add_mul, Int.one_mul]
  omega

theorem guard (he : estimate u v d a q r) (hr : uint.Z r < 2^32) :
    (2^32 ≤ uint.Z q ∨ uint.Z (W64 4294967296 * r + v) < uint.Z (q * b)) ↔
    uint.Z u * 2^32 + uint.Z v < uint.Z q * uint.Z d := by
  have hv := h.next
  have hu := h.fits
  by_cases hq : 2^32 ≤ uint.Z q
  · have := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ uint.Z d by word)
    exact iff_of_true (.inl hq) (by omega)
  have hb := h.low
  have hb0 : 0 ≤ uint.Z b := by word
  have hm : uint.Z (q * b) = uint.Z q * uint.Z b := by
    have hx := Int.mul_le_mul_of_nonneg_right (show uint.Z q ≤ 2^32 - 1 by omega) hb0
    rw [word_mul_mod, Int.emod_eq_of_lt (Int.mul_nonneg (by word) hb0) (by omega)]
  have hc : uint.Z (W64 4294967296 * r + v) = 2^32 * uint.Z r + uint.Z v := by word
  rw [hm, hc, he.1, h.split, Int.mul_add (uint.Z q), ← Int.mul_assoc]
  omega

theorem correct (he : estimate u v d a q r) (hr : uint.Z r < 2^32)
    (hg : uint.Z u * 2^32 + uint.Z v < uint.Z q * uint.Z d) :
    estimate u v d a (q - W64 1) (r + a) := by
  have ha := h.split
  have hb : 0 ≤ uint.Z b := by word
  have hd : uint.Z d < 2^64 := by word
  have hp : 0 < uint.Z q := by
    by_cases hz : uint.Z q = 0
    · rw [hz, Int.zero_mul] at hg; word
    word
  have hq : uint.Z (q - W64 1) = uint.Z q - 1 := by word
  have hs : uint.Z (r + a) = uint.Z r + uint.Z a := by word
  unfold estimate
  rw [hq, hs, Int.sub_add_cancel, Int.sub_mul, Int.one_mul]
  exact ⟨by have := he.1; omega, hg⟩

theorem done (he : estimate u v d a q r)
    (hg : uint.Z q * uint.Z d ≤ uint.Z u * 2^32 + uint.Z v) : digitResult u v d q := by
  have hu := h.fits
  have hv := h.next
  have hd : uint.Z d < 2^64 := by word
  have hq : uint.Z q < 2^32 := by
    apply Classical.byContradiction
    intro hn
    have := Int.mul_le_mul_of_nonneg_right (show 2^32 ≤ uint.Z q by omega) (show 0 ≤ uint.Z d by word)
    omega
  have hh := he.2
  rw [Int.add_mul, Int.one_mul] at hh
  have hm : uint.Z (u * W64 4294967296 + v - q * d) =
      (uint.Z u * 2^32 + uint.Z v - uint.Z q * uint.Z d) % 2^64 := by
    rw [Int.sub_emod, ← word_mul_mod]
    generalize q * d = w
    word
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at hm
  exact ⟨hq, by omega, by omega⟩

theorem stop (he : estimate u v d a q r) (hr : 2^32 ≤ uint.Z r) : digitResult u v d q := by
  have hu := h.fits
  have hd := h.split
  have hb := h.low
  have ha := h.high
  have hv : 0 ≤ uint.Z v := by word
  have he' := he.1
  have hq : uint.Z q < 2^32 := by
    apply Classical.byContradiction
    intro hn
    have := Int.mul_le_mul_of_nonneg_right (show 2^32 ≤ uint.Z q by omega) (Int.le_of_lt ha)
    omega
  have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hq) (show 0 ≤ uint.Z b by word)
  apply h.done he
  rw [hd, Int.mul_add, ← Int.mul_assoc]
  omega

end Digit

theorem shift_scale (x s : w64) (h : uint.Z x * 2^uint.nat s < 2^64) :
    uint.Z (x <<< s) = uint.Z x * 2^uint.nat s := by
  unfold uint.Z uint.nat at *
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Int.natCast_emod,
    Int.natCast_mul, Int.natCast_pow, Int.natCast_pow]
  exact Int.emod_eq_of_lt (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (Int.pow_pos (by decide)))) h

structure Scaled (hi lo y s u w d : w64) : Prop where
  norm : 2^63 ≤ uint.Z d
  scale : uint.Z d = uint.Z y * 2^uint.nat s
  dividend : uint.Z u * 2^64 + uint.Z w = (uint.Z hi * 2^64 + uint.Z lo) * 2^uint.nat s
  fits : uint.Z u < uint.Z d

theorem scale_division (hi lo y s : w64) (hy : uint.Z hi < uint.Z y)
    (hs : uint.Z s < 64 ∧ 2^63 ≤ uint.Z y * 2^uint.nat s ∧ uint.Z y * 2^uint.nat s < 2^64) :
    Scaled hi lo y s (hi <<< s ||| lo >>> (W64 64 - s)) (lo <<< s) (y <<< s) := by
  let t := W64 64 - s
  have ht : s.toNat + t.toNat = 64 := by unfold t; word
  have hd := shift_scale y s hs.2.2
  have hp : 0 < (2 : Int)^s.toNat := Int.pow_pos (by decide)
  have hu := Int.mul_lt_mul_of_pos_right hy hp
  have nh := shift_left_step hi lo s t ht
  have nl := shift_left_step lo (W64 0) s t ht
  rw [show W64 0 >>> t = W64 0 by simp, show lo <<< s ||| W64 0 = lo <<< s by simp, show uint.Z (W64 0) = 0 from rfl] at nl
  rw [Int.mul_comm _ (uint.Z hi)] at nh
  have he : uint.Z (hi >>> t) = 0 := by
    have h0 : 0 ≤ uint.Z (hi >>> t) := by word
    have h1 := shift_left_step hi (W64 0) s t ht
    rw [show W64 0 >>> t = W64 0 by simp, show hi <<< s ||| W64 0 = hi <<< s by simp, show uint.Z (W64 0) = 0 from rfl,
      Int.mul_comm _ (uint.Z hi)] at h1
    have : 0 ≤ uint.Z (hi <<< s) := by word
    unfold uint.nat at hs
    omega
  rw [he] at nh
  have eq : uint.Z (hi <<< s ||| lo >>> t) * 2^64 + uint.Z (lo <<< s) =
      (uint.Z hi * 2^64 + uint.Z lo) * 2^s.toNat := by grind
  refine ⟨by rw [hd]; exact hs.2.1, hd, eq, ?_⟩
  have hlt := Int.mul_lt_mul_of_pos_right
    (show uint.Z hi * 2^64 + uint.Z lo < uint.Z y * 2^64 by word) hp
  unfold uint.nat at hd
  rw [← eq, Int.mul_right_comm, ← hd] at hlt
  have : 0 ≤ uint.Z (lo <<< s) := by word
  change uint.Z (hi <<< s ||| lo >>> t) < _
  omega

namespace Scaled
variable {hi lo y s u w d : w64} (h : Scaled hi lo y s u w d)
include h

theorem digit (x v : w64) (hx : uint.Z x < uint.Z d) (hv : uint.Z v < 2^32) :
    Digit x v d (d >>> W64 32) (d &&& W64 4294967295) := by
  obtain ⟨he, hb⟩ := split_halves d
  have := h.norm
  exact ⟨he, hb, by omega, hx, hv⟩

theorem unscale (q r : w64)
    (he : uint.Z u * 2^64 + uint.Z w = uint.Z q * uint.Z d + uint.Z r)
    (hr : uint.Z r < uint.Z d) :
    uint.Z hi * 2^64 + uint.Z lo = uint.Z q * uint.Z y + uint.Z (r >>> s) ∧
    uint.Z (r >>> s) < uint.Z y := by
  have hp : 0 < (2 : Int) ^ s.toNat := Int.pow_pos (by decide)
  rw [h.dividend, h.scale] at he
  rw [h.scale] at hr
  unfold uint.nat at he hr
  rw [← Int.mul_assoc] at he
  have eq : uint.Z r = (uint.Z hi * 2^64 + uint.Z lo - uint.Z q * uint.Z y) * 2^s.toNat := by
    rw [Int.sub_mul]; omega
  have hs : uint.Z (r >>> s) = uint.Z hi * 2^64 + uint.Z lo - uint.Z q * uint.Z y := by
    have hdiv : uint.Z (r >>> s) = uint.Z r / 2^s.toNat := by
      unfold uint.Z
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [Int.natCast_ediv, Int.natCast_pow]; rfl
    rw [hdiv, eq, Int.mul_ediv_cancel _ (by omega)]
  rw [eq, ← hs] at hr
  exact ⟨by omega, Int.lt_of_mul_lt_mul_right hr (Int.le_of_lt hp)⟩

theorem finish (q₁ q₀ : w64)
    (h₁ : digitResult u (w >>> W64 32) d q₁)
    (h₀ : digitResult (u * W64 4294967296 + (w >>> W64 32) - q₁ * d)
      (w &&& W64 4294967295) d q₀) :
    let mid := u * W64 4294967296 + (w >>> W64 32) - q₁ * d
    let rem := mid * W64 4294967296 + (w &&& W64 4294967295) - q₀ * d
    uint.Z hi * 2^64 + uint.Z lo = uint.Z (q₁ * W64 4294967296 + q₀) * uint.Z y + uint.Z (rem >>> s) ∧
    uint.Z (rem >>> s) < uint.Z y := by
  obtain ⟨hq₁, he₁, -⟩ := h₁
  obtain ⟨hq₀, he₀, hr⟩ := h₀
  apply h.unscale _ _ _ hr
  rw [show uint.Z (q₁ * W64 4294967296 + q₀) = uint.Z q₁ * 2^32 + uint.Z q₀ by word,
    Int.add_mul, Int.mul_right_comm (uint.Z q₁), (split_halves w).1]
  omega

end Scaled
end Perennial.math.bits
