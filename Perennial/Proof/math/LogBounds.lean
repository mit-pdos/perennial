/- Finite intermediate results for the portable logarithm. -/
module

public import Perennial.Proof.math.PortableLog
public import Perennial.Golang.Theory.FloatRound

@[expose] public section

namespace Perennial.math.LogEval
open ieee754 ieee754.binary64

/-- The decoded magnitude is at most n. Integer bounds up to 2 ^ 53 are
representable, so rounding preserves them. -/
def Bounded (x : w64) (n : Nat) : Prop :=
  ∃ s m, binary64.decode x = .finite s m ∧ m ≤ (n : Rat)

private theorem exactBits {s m v y} (h : v = FloatValue.finite s m) (rep : binary64.Rep m)
    (hy : float64Encodes v y) : y = bits v ∧ binary64.decode y = .finite s m := by
  subst v
  obtain ⟨b, hb, hd⟩ := encode_rep s rep
  simp only [float64Encodes, Format.encodes, hb] at hy
  subst y
  exact ⟨by simp [bits, hb]; rfl, hd⟩

private theorem rounded {s q v y n} (h : v = binary64.round s q)
    (h0 : 0 ≤ q) (hn : q ≤ (n : Nat)) (small : n ≤ 2 ^ 53)
    (hy : float64Encodes v y) : y = bits v ∧ Bounded y n := by
  obtain ⟨m, hm, rep, _, le⟩ := round_between s rep_zero (rep_natCast_le small) h0 hn
  obtain ⟨eq, hd⟩ := exactBits (h.trans hm) rep hy
  exact ⟨eq, s, m, hd, le⟩

private theorem sum {s t a b v y n} (h : v = binary64.addValue (.finite s a) (.finite t b))
    (lo : -((n : Nat) : Rat) ≤ signed s a + signed t b)
    (hi : signed s a + signed t b ≤ (n : Rat)) (small : n ≤ 2 ^ 53)
    (hy : float64Encodes v y) : y = bits v ∧ Bounded y n := by
  simp only [Format.addValue] at h
  split at h
  · obtain ⟨eq, hd⟩ := exactBits h rep_zero hy
    exact ⟨eq, _, _, hd, Rat.natCast_nonneg⟩
  unfold Format.roundRat at h
  apply rounded h _ _ small hy <;> split <;> grind

private theorem range {x s m n} (h : binary64.decode x = .finite s m) (le : m ≤ ((n : Nat) : Rat))
    (t : Bool) : -(n : Rat) ≤ signed t m ∧ signed t m ≤ (n : Rat) := by
  have := (rep_of_decode h).nonneg
  cases t <;> simp only [signed, Bool.false_eq_true, ↓reduceIte] <;> grind

theorem add {x y z m n} (h : float64Encodes (float64Add x y) z)
    (a : Bounded x m) (b : Bounded y n) (small : m + n ≤ 2 ^ 53) :
    z = bits (float64Add x y) ∧ Bounded z (m + n) := by
  obtain ⟨s, _, hx, lx⟩ := a
  obtain ⟨t, _, hy, ly⟩ := b
  have := range hx lx s
  have := range hy ly t
  apply sum (by rw [float64Add, Format.add_unseal]; unfold Format.addDef; rw [hx, hy]) _ _ small h <;>
    rw [Rat.natCast_add] <;> grind

theorem sub {x y z m n} (h : float64Encodes (float64Sub x y) z)
    (a : Bounded x m) (b : Bounded y n) (small : m + n ≤ 2 ^ 53) :
    z = bits (float64Sub x y) ∧ Bounded z (m + n) := by
  obtain ⟨s, _, hx, lx⟩ := a
  obtain ⟨t, _, hy, ly⟩ := b
  have := range hx lx s
  have := range hy ly (!t)
  apply sum (by rw [float64Sub, Format.sub_unseal]; unfold Format.subDef; rw [hx, hy, FloatValue.neg]) _ _ small h <;>
    rw [Rat.natCast_add] <;> grind

theorem mul {x y z m n} (h : float64Encodes (float64Mul x y) z)
    (a : Bounded x m) (b : Bounded y n) (small : m * n ≤ 2 ^ 53) :
    z = bits (float64Mul x y) ∧ Bounded z (m * n) := by
  obtain ⟨s, _, hx, lx⟩ := a
  obtain ⟨t, _, hy, ly⟩ := b
  have ax := (rep_of_decode hx).nonneg
  have ay := (rep_of_decode hy).nonneg
  apply rounded (by rw [float64Mul, Format.mul_unseal]; unfold Format.mulDef; rw [hx, hy]) _ _ small h
  · exact Rat.mul_nonneg ax ay
  rw [Rat.natCast_mul]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right lx ay)
    (Rat.mul_le_mul_of_nonneg_left ly Rat.natCast_nonneg)

/-- After the possible doubling the fraction lies in [0,2]. Subtracting one
therefore gives |f| ≤ 1 and the denominator 2 + f is at least one. -/
def Reduced (fr : w64) : Prop :=
  ∃ m, binary64.decode fr = .finite false m ∧ m ≤ 2

theorem fraction {x} (hx : portableLogDomain x) :
    ∃ m, binary64.decode (logFraction x) = .finite false m ∧ m ≤ 1 := by
  obtain ⟨_, hd, _⟩ := hx
  have sign := msb_of_decode_finite hd
  have hs : (logFraction x).msb = false := by
    simp [logFraction, BitVec.msb_or, BitVec.msb_and, sign]; decide
  have he : (logFraction x).toNat / 2 ^ 52 % 2 ^ 11 = 1022 := by
    rw [← exp_field]
    have e : (logFraction x >>> W64 52 &&& W64 2047) = W64 1022 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      change (((logFraction x) >>> (52 : Nat)) &&& W64 2047).getLsbD i = _
      unfold logFraction
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or]
      generalize x.getLsbD (52 + i) = b
      revert b i
      decide
    rw [e]; rfl
  rw [decode_eq_fields, hs, he]
  have ht := Nat.mod_lt (logFraction x).toNat (by decide : 0 < 2 ^ 52)
  generalize (logFraction x).toNat % 2 ^ 52 = t at ht ⊢
  have h := (normal_lt_one_iff (E := 1022) ht).mpr (by decide)
  refine ⟨_, ?_, Rat.le_of_lt h⟩
  simp only [decodeFields, w_eq, t_eq, bias_eq, show (1022 : Nat) ≠ 2 ^ 11-1 by decide,
    show (1022 : Nat) ≠ 0 by decide, ite_false, Rat.natCast_add, Rat.natCast_pow, Rat.natCast_ofNat]
  rfl

theorem double {x y} (hx : portableLogDomain x)
    (h : float64Encodes (float64Mul (logFraction x) (W64 0x4000000000000000)) y) :
    y = bits (float64Mul (logFraction x) (W64 0x4000000000000000)) ∧ Reduced y := by
  obtain ⟨m, hd, le⟩ := fraction hx
  have eq : float64Mul (logFraction x) (W64 0x4000000000000000) = binary64.round false (m * 2) := by
    rw [float64Mul, Format.mul_unseal]; unfold Format.mulDef
    rw [hd, show binary64.decode (W64 0x4000000000000000) = .finite false 2 by decide +kernel]
    rfl
  obtain ⟨r, hr, rep, _, hi⟩ := round_between false rep_zero (rep_natCast_le (n := 2) (by decide))
    (Rat.mul_nonneg (rep_of_decode hd).nonneg (by decide : (0 : Rat) ≤ 2)) (by grind)
  obtain ⟨e, d⟩ := exactBits (eq.trans hr) rep h
  exact ⟨e, r, d, hi⟩

theorem subtractOne {x y} (a : Reduced x)
    (h : float64Encodes (float64Sub x (W64 0x3ff0000000000000)) y) :
    y = bits (float64Sub x (W64 0x3ff0000000000000)) ∧ Bounded y 1 := by
  obtain ⟨m, hd, le⟩ := a
  have := (rep_of_decode hd).nonneg
  apply sum (by rw [float64Sub, Format.sub_unseal]; unfold Format.subDef
                rw [hd, decode_one, FloatValue.neg]) _ _ (by decide) h <;>
    simp [signed] <;> grind

theorem denominator {x y} (a : Bounded x 1)
    (h : float64Encodes (float64Add (W64 0x4000000000000000) x) y) :
    y = bits (float64Add (W64 0x4000000000000000) x) ∧
      ∃ m, binary64.decode y = .finite false m ∧ 1 ≤ m := by
  obtain ⟨s, m, hd, le⟩ := a
  have := range hd le s
  have lo : 1 ≤ 2 + signed s m := by grind
  have hi : 2 + signed s m ≤ 3 := by grind
  have eq : float64Add (W64 0x4000000000000000) x = binary64.round false (2 + signed s m) := by
    rw [float64Add, Format.add_unseal]; unfold Format.addDef
    rw [hd, show binary64.decode (W64 0x4000000000000000) = .finite false 2 by decide +kernel]
    simp only [Format.addValue, show signed false 2 = 2 by rfl, ite_eq_right (show 2 + signed s m ≠ 0 by grind),
      Format.roundRat, show ¬ 2 + signed s m < 0 by grind, decide_false, ite_false]
  obtain ⟨r, hr, rep, low, _⟩ := round_between false (rep_natCast_le (n := 1) (by decide))
    (rep_natCast_le (n := 3) (by decide)) lo hi
  obtain ⟨e, d⟩ := exactBits (eq.trans hr) rep h
  exact ⟨e, r, d, low⟩

theorem quotient {x y z} (a : Bounded x 1)
    (b : ∃ m, binary64.decode y = .finite false m ∧ 1 ≤ m)
    (h : float64Encodes (float64Div x y) z) :
    z = bits (float64Div x y) ∧ Bounded z 1 := by
  obtain ⟨s, m, hx, lx⟩ := a
  obtain ⟨d, hy, lo⟩ := b
  have pos : 0 < d := by grind
  have ne := (Rat.ne_of_lt pos).symm
  have eq : float64Div x y = binary64.round (s ^^ false) (m / d) := by
    unfold float64Div; rw [Format.div_unseal]; unfold Format.divDef
    rw [hx, hy]; simp [ne]
  have ge : 0 ≤ m / d := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (rep_of_decode hx).nonneg (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  apply rounded eq ge _ (by decide) h
  have := Rat.mul_le_mul_of_nonneg_left lo ge
  rw [Rat.mul_one, Rat.div_mul_cancel ne] at this; exact Rat.le_trans this lx

theorem exponent {ki : w64} (h : ki.toInt.natAbs ≤ 1025) :
    Bounded (int64ToFloat64 ki) 1025 := by
  exact ⟨_, _, decode_int64ToFloat64 (by omega), by exact_mod_cast h⟩

theorem normal {x} (hx : portableLogDomain x) : normal64 x := by
  obtain ⟨m, hd, le⟩ := hx
  have pos := pow2_pos (-1022)
  refine ⟨?_, by simp [hd], by simp [hd], ?_, ?_⟩
  · rw [float64Eq_zero hd]; simp only [decide_eq_false_iff_not]; grind
  · rw [float64IsNaN_eq, hd]; rfl
  · simp only [needsNormalization, float64Leb, float64Eq, Format.leb_unseal, Format.eq_unseal,
      Format.lebDef, Format.eqDef, decode_abs, hd, FloatValue.withSign,
      show binary64.decode (W64 4503599627370496) = .finite false (pow2 (-1022)) by decide +kernel,
      signed, Bool.false_eq_true, ite_false, decide_le_and_ne]
    exact decide_eq_false (Rat.not_lt.mpr le)

theorem guards {x} (hx : portableLogDomain x) :
    float64Leb (W64 4503599627370496) x = true ∧
    (float64Leb x (W64 0x7ff0000000000000) && !float64Eq x (W64 0x7ff0000000000000)) = true ∧
    (float64Leb x (W64 0) && !float64Eq x (W64 0)) = false := by
  obtain ⟨m, hd, le⟩ := hx
  have hz := float64Lt_zero hd (rep_of_decode hd).nonneg
  refine ⟨?_, ?_, hz.trans rfl⟩ <;>
    simp only [float64Leb, float64Eq, Format.leb_unseal, Format.eq_unseal,
      Format.lebDef, Format.eqDef, hd, signed, Bool.false_eq_true, ite_false, decide_eq_true le,
      show binary64.decode (W64 4503599627370496) = .finite false (pow2 (-1022)) by decide +kernel,
      show binary64.decode (W64 0x7ff0000000000000) = .inf false by decide +kernel]; rfl

theorem exponentBounds (x : w64) :
    (logExponent x).toInt.natAbs ≤ 1025 ∧ (logExponent x - W64 1).toInt.natAbs ≤ 1025 := by
  have h : (((x >>> 52) &&& W64 2047) : w64).toNat ≤ 2047 := by
    change ((x >>> W64 52) &&& W64 2047).toNat ≤ 2047
    rw [exp_field]; omega
  unfold logExponent
  generalize ((x >>> 52) &&& W64 2047) = e at *
  simp only [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, BitVec.toNat_add, BitVec.toNat_sub,
    show (W64 1023).toNat = 1023 by decide, show (W64 1).toNat = 1 by decide, decide_eq_true_eq]
  split <;> split <;> omega

end Perennial.math.LogEval
