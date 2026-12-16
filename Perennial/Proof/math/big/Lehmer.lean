/- The one-word Euclidean simulation used by Lehmer's GCD algorithm. -/
module

public import Perennial.Proof.math.big.SignedWords
public import Perennial.Proof.math.bits.Division

@[expose] public section

namespace Perennial.math.big

/-- The leading digits are taken at the same scale, with an implicit
zero for a shorter second argument. -/
structure LeadingPair (A B a b D : Int) : Prop where
  scale : 0 < D
  lowA : a * D ≤ A
  highA : A < a * D + D
  lowB : b * D ≤ B
  highB : B < b * D + D

/-- A simultaneous reduction with determinant ±1. -/
structure LehmerReduction (A B u v w t : Int) (even : Bool) : Prop where
  det : u * t - v * w = if even then 1 else -1
  order : if even then 0 < t*B - v*A ∧ t*B - v*A ≤ u*A - w*B
    else 0 < v*A - t*B ∧ v*A - t*B ≤ w*B - u*A
  monotone : u ≤ v ∧ w ≤ t

/-- The live pair of rows is one iteration ahead of the returned pair.
The stopping test certifies that the live rows work on the full inputs. -/
structure LehmerState (a b c d u v w t : Int) (even : Bool) : Prop where
  ordered : d ≤ c
  positive : 0 < t
  left : u + v ≤ w + t
  right : v ≤ t
  det : u * t - v * w = if even then -1 else 1
  first : c = if even then w*b - u*a else u*a - w*b
  second : d = if even then v*a - t*b else t*b - v*a
  bound : a = t*c + w*d
  growth : w ≠ 0 → u ≤ v ∧ w ≤ t

namespace LehmerState

theorem start {a b : Int} (h : b ≤ a) :
    LehmerState a b a b 1 0 0 1 false := by
  constructor <;> simp [h]

variable {a b c d u v w t : Int} {even : Bool}

theorem fits (s : LehmerState a b c d u v w t even) (hd : t ≤ d) (hw : 0 ≤ w) :
    w + t ≤ a := by
  have ht := s.positive
  have hc := s.ordered
  have h1 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (Int.le_of_lt ht)
  have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hw
  rw [Int.mul_one] at h1 h2
  rw [s.bound]
  omega

theorem step (s : LehmerState a b c d u v w t even) (q r : Int)
    (hq : 1 ≤ q) (hr : 0 ≤ r ∧ r < d) (he : c = d*q + r)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    LehmerState a b d r v (u + q*v) t (w + q*t) (!even) ∧
      u + q*v ≤ w + q*t ∧ w + q*t ≤ a := by
  have ht := s.positive
  have h1 := Int.mul_le_mul_of_nonneg_left s.right (show 0 ≤ q - 1 by omega)
  simp only [Int.sub_mul, Int.one_mul] at h1
  have h2 := Int.mul_le_mul_of_nonneg_right hq hv
  have h3 := Int.mul_le_mul_of_nonneg_right hq (Int.le_of_lt ht)
  rw [Int.one_mul] at h2 h3
  have h4 := s.left
  have h5 := s.right
  have h6 : a = (w + q*t)*d + t*r := by rw [s.bound, he]; grind
  have h7 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega)
    (show 0 ≤ w + q*t by omega)
  rw [Int.mul_one] at h7
  have h8 := Int.mul_nonneg (Int.le_of_lt ht) hr.1
  refine ⟨?_, by omega, by omega⟩
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, h6, fun _ => by omega⟩
  · have := s.det
    cases even <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at * <;> grind
  · cases even <;> simpa using s.second
  have hfirst := s.first
  have hsecond := s.second
  cases even <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at * <;> grind

theorem certify (s : LehmerState a b c d u v w t even)
    {A B D : Int} (digits : LeadingPair A B a b D)
    (guard : t ≤ d ∧ w + t ≤ c - d)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hn : w ≠ 0) :
    LehmerReduction A B u v w t (!even) := by
  have ht := s.positive
  have hD := digits.scale
  have hd := Int.mul_le_mul_of_nonneg_right guard.1 (Int.le_of_lt hD)
  have hc := Int.mul_le_mul_of_nonneg_right guard.2 (Int.le_of_lt hD)
  have hvd := Int.mul_le_mul_of_nonneg_right s.right (Int.le_of_lt hD)
  have hcd := Int.mul_le_mul_of_nonneg_right s.left (Int.le_of_lt hD)
  have a0 := Int.mul_le_mul_of_nonneg_left digits.lowA hv
  have a1 := Int.mul_le_mul_of_nonneg_left digits.lowA hu
  have a2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt digits.highA) hu
  have b0 := Int.mul_le_mul_of_nonneg_left digits.lowB (Int.le_of_lt ht)
  have b1 := Int.mul_le_mul_of_nonneg_left digits.lowB hw
  have b2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt digits.highB) hw
  have b3 := Int.mul_lt_mul_of_pos_left digits.highB ht
  have htD := Int.mul_pos ht hD
  have a3 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt digits.highA) hv
  have strict : v*A < v*(a*D) + t*D := by
    by_cases zero : v = 0
    · simp [zero, htD]
    have := Int.mul_lt_mul_of_pos_left digits.highA (by omega : 0 < v)
    rw [Int.mul_add] at this
    omega
  have cD := congrArg (fun i => i * D) s.first
  have dD := congrArg (fun i => i * D) s.second
  refine ⟨?_, ?_, s.growth hn⟩
  · cases even <;> simpa using s.det
  cases even <;>
    simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Int.sub_mul,
      Int.add_mul, Int.mul_add, Int.mul_assoc] at cD dD a2 a3 b2 b3 hc hcd ⊢ <;> omega

end LehmerState

theorem coefficient_exact (u v q : w64) (h : uint.Z u + uint.Z q * uint.Z v < 2^64) :
    uint.Z (u + q*v) = uint.Z u + uint.Z q * uint.Z v := by
  have low : 0 ≤ uint.Z q * uint.Z v := Int.mul_nonneg (by word) (by word)
  have high : uint.Z q * uint.Z v < 2^64 := by word
  have he := math.bits.word_mul_mod q v
  rw [Int.emod_eq_of_lt low high] at he
  word

theorem word_quotient_pos (c d : w64) (h : 0 < uint.Z d) (h' : uint.Z d ≤ uint.Z c) :
    1 ≤ uint.Z (c / d) := by
  have hd := math.bits.div_word c d h
  by_cases hz : uint.Z (c / d) = 0
  · rw [hz, Int.zero_mul] at hd
    omega
  have : 0 ≤ uint.Z (c/d) := Int.natCast_nonneg _
  omega

theorem LehmerState.advance {a b : Int} {c d u v w t : w64} {even : Bool}
    (s : LehmerState a b (uint.Z c) (uint.Z d) (uint.Z u) (uint.Z v) (uint.Z w) (uint.Z t) even)
    (ha : a < 2^64) (hp : 0 < uint.Z d) :
    LehmerState a b (uint.Z d) (uint.Z (c % d)) (uint.Z v) (uint.Z (u + c/d*v))
      (uint.Z t) (uint.Z (w + c/d*t)) (!even) ∧
    uint.Z (u + c/d*v) = uint.Z u + uint.Z (c/d)*uint.Z v ∧
    uint.Z (w + c/d*t) = uint.Z w + uint.Z (c/d)*uint.Z t := by
  have hq := word_quotient_pos c d hp s.ordered
  have hr := math.bits.div_word c d hp
  obtain ⟨s', h1, h2⟩ := s.step _ _ hq ⟨by word, hr.2⟩
    (by rw [Int.mul_comm]; exact hr.1) (by word) (by word) (by word)
  rw [coefficient_exact u v _ (by omega), coefficient_exact w t _ (by omega)]
  exact ⟨s', rfl, rfl⟩


end Perennial.math.big
