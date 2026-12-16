/- Word arithmetic at the end of Lehmer's algorithm. -/
module

public import Perennial.Proof.math.big.GcdState

@[expose] public section

namespace Perennial.math.big

variable {a b u v : Int} {A B : w64}

theorem GcdState.word (s : GcdState a b (uint.Z A) (uint.Z B) u v) (hb : 0 < uint.Z B) :
    GcdState a b (uint.Z B) (uint.Z (A%B)) v (u - uint.Z (A/B)*v) := by
  have h := s.euclidean hb
  rw [Int.tdiv_eq_ediv_of_nonneg (by word), Int.tmod_eq_emod_of_nonneg (by word)] at h
  simpa only [uint.Z, BitVec.toNat_udiv, BitVec.toNat_umod, Int.natCast_ediv,
    Int.natCast_emod] using h

structure WordGcd (a b u v : Int) (A B c d p q r t : w64) (even : Bool) : Prop where
  rows : LehmerState (uint.Z A) (uint.Z B) (uint.Z c) (uint.Z d)
    (uint.Z p) (uint.Z q) (uint.Z r) (uint.Z t) (!even)
  gcd : GcdState a b (uint.Z c) (uint.Z d)
    (u * signedWord (!even) p + v * signedWord even r)
    (u * signedWord even q + v * signedWord (!even) t)

theorem WordGcd.start (s : GcdState a b (uint.Z A) (uint.Z B) u v) :
    WordGcd a b u v A B A B (W64 1) (W64 0) (W64 0) (W64 1) true := by
  constructor
  · exact LehmerState.start s.ordered
  simpa only [signedWord, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Int.neg_zero, Int.mul_zero, Int.mul_one, Int.zero_add, Int.add_zero,
    show uint.Z (W64 1) = 1 by rfl, show uint.Z (W64 0) = 0 by rfl] using s

theorem WordGcd.step {c d p q r t : w64} {even : Bool}
    (s : WordGcd a b u v A B c d p q r t even) (hd : 0 < uint.Z d) :
    WordGcd a b u v A B d (c%d) q (p + c/d*q) t (r + c/d*t) (!even) := by
  obtain ⟨rows, hq, ht⟩ := s.rows.advance (by word) hd
  refine ⟨rows, ?_⟩
  rw [Bool.not_not]
  have h := s.gcd.word hd
  refine Eq.mp (congrArg (GcdState a b (uint.Z d) (uint.Z (c%d))
    (u * signedWord even q + v * signedWord (!even) t)) ?_) h
  cases even <;> simp [signedWord, hq, ht] <;> grind

end Perennial.math.big
