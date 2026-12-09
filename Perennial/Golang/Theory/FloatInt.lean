/-
The integer and fractional parts of `float64`s, and the facts about the IEEE 754 model
(`Perennial/Golang/Defn/Float.lean`) that the proofs of `math.Trunc`, `math.Modf`, `math.Floor`
and `math.Ceil` need:

* the values those functions compute (`FloatValue.trunc`, `.fract`, `.floor`, `.ceil`), exact
  on every input, signed zeros included;
* the rationals a `float64` represents exactly (`binary64.Rep`: an integer significand below
  `2 ^ 53` times `2 ^ k`, `-1074 ≤ k ≤ 971`): rounding leaves them (`round_rep`), their encoding
  decodes back to them (`decode_of_encodes_rep`), and they are closed under `⌊·⌋`, the fractional
  part and, off the integers, `⌊·⌋ + 1`; so the subtraction `f - Trunc(f)` and `floor`'s `d + 1`
  are exact (no gradual-underflow loss: the fractional part of a `float64` is on its grid);
* clearing the low `52 - e` bits of a `float64` of exponent `e` (`0 ≤ e < 52`) is its truncation
  (`decode_clear_low`);
* the sign bit: a bit pattern with the same low 63 bits decodes to the same value with the
  other sign (`decode_of_low_eq`), which is `Abs` and `Copysign`.
-/
module

public import Perennial.Golang.Theory.Float

@[expose] public section

namespace Perennial

open ieee754

namespace ieee754

namespace FloatValue

/-- Rounding to an integer toward zero (IEEE 754 roundToIntegralTowardZero, §5.9), the sign kept
(`Trunc(-0.5) = -0`). -/
def trunc : FloatValue → FloatValue
  | .finite s m => .finite s (m.floor : Rat)
  | v => v

/-- The fractional part `x - trunc x`, with `x`'s sign (`Modf`'s second result); NaN for `±∞`
(`∞ - ∞`) and NaN. -/
def fract : FloatValue → FloatValue
  | .finite s m => .finite s (m - (m.floor : Rat))
  | _ => .nan

/-- Rounding to an integer toward `-∞` (roundToIntegralTowardNegative), the sign kept
(`Floor(-0) = -0`). -/
def floor : FloatValue → FloatValue
  | .finite s m => .finite s (if s then (m.ceil : Rat) else (m.floor : Rat))
  | v => v

/-- Rounding to an integer toward `+∞` (roundToIntegralTowardPositive), the sign kept
(`Ceil(-0.5) = -0`). -/
def ceil : FloatValue → FloatValue
  | .finite s m => .finite s (if s then (m.floor : Rat) else (m.ceil : Rat))
  | v => v

/-- The value with sign `b` (`Copysign`); NaN stays NaN. -/
def withSign (b : Bool) : FloatValue → FloatValue
  | .nan => .nan
  | .inf _ => .inf b
  | .finite _ m => .finite b m

theorem ceil_eq_neg_floor_neg (v : FloatValue) : v.neg.floor.neg = v.ceil := by
  cases v with
  | nan => rfl
  | inf s => simp [neg, floor, ceil]
  | finite s m => cases s <;> simp [neg, floor, ceil]

end FloatValue

/-- The rational value of a finite `ceil` is the ceiling of the rational value. -/
theorem signed_ceil (s : Bool) (m : Rat) :
    signed s (if s then (m.floor : Rat) else (m.ceil : Rat)) = (((signed s m).ceil : Int) : Rat) := by
  cases s
  · simp [signed]
  · simp only [signed, ite_true]
    rw [Rat.ceil_eq_neg_floor_neg, Rat.neg_neg]
    push_cast; rfl

/-- The rational value of a finite `floor` is the floor of the rational value. -/
theorem signed_floor (s : Bool) (m : Rat) :
    signed s (if s then (m.ceil : Rat) else (m.floor : Rat)) = (((signed s m).floor : Int) : Rat) := by
  cases s
  · simp [signed]
  · simp only [signed, ite_true]
    rw [Rat.ceil_eq_neg_floor_neg]
    push_cast; exact Rat.neg_neg _

/-! ## Floors of rationals -/

theorem intCast_natCast (n : Nat) : (((n : Int)) : Rat) = (n : Rat) := by norm_cast

theorem floor_eq_of {q : Rat} {z : Int} (h1 : (z : Rat) ≤ q) (h2 : q < (z : Rat) + 1) :
    q.floor = z := by
  have a := Rat.le_floor_iff.mpr h1
  have b : q.floor < z + 1 := Rat.floor_lt_iff.mpr (by push_cast; exact h2)
  omega

theorem pow2_neg_natCast_mul (j : Nat) : pow2 (-(j : Int)) * ((2 ^ j : Nat) : Rat) = 1 := by
  rw [← pow2_natCast, ← pow2_add, show -(j : Int) + j = 0 by omega, pow2_zero]

/-- `N * 2 ^ (-j)` is `N / 2 ^ j` plus `(N % 2 ^ j) * 2 ^ (-j)`, the latter in `[0, 1)`. -/
theorem natCast_mul_pow2_neg (N j : Nat) :
    (N : Rat) * pow2 (-(j : Int)) = ((N / 2 ^ j : Nat) : Rat) + ((N % 2 ^ j : Nat) : Rat) * pow2 (-(j : Int)) := by
  have hN : (N : Rat) = ((N / 2 ^ j : Nat) : Rat) * ((2 ^ j : Nat) : Rat) + ((N % 2 ^ j : Nat) : Rat) := by
    have := Nat.div_add_mod N (2 ^ j)
    have h : N = N / 2 ^ j * 2 ^ j + N % 2 ^ j := by rw [Nat.mul_comm]; omega
    conv => lhs; rw [h]
    push_cast; rfl
  rw [hN, Rat.add_mul, Rat.mul_assoc, Rat.mul_comm ((2 ^ j : Nat) : Rat), pow2_neg_natCast_mul,
    Rat.mul_one]

theorem mod_mul_pow2_neg_lt_one (N j : Nat) : ((N % 2 ^ j : Nat) : Rat) * pow2 (-(j : Int)) < 1 := by
  have hr : ((N % 2 ^ j : Nat) : Rat) < ((2 ^ j : Nat) : Rat) := by
    have := Nat.mod_lt N (Nat.two_pow_pos j); exact_mod_cast this
  have := Rat.mul_lt_mul_of_pos_right hr (pow2_pos (-(j : Int)))
  rwa [Rat.mul_comm ((2 ^ j : Nat) : Rat), pow2_neg_natCast_mul] at this

theorem mod_mul_pow2_neg_nonneg (N j : Nat) : 0 ≤ ((N % 2 ^ j : Nat) : Rat) * pow2 (-(j : Int)) :=
  Rat.mul_nonneg Rat.natCast_nonneg (Format.pow2_nonneg _)

/-- `⌊N * 2 ^ (-j)⌋ = N / 2 ^ j`. -/
theorem floor_natCast_mul_pow2_neg (N j : Nat) :
    ((N : Rat) * pow2 (-(j : Int))).floor = ((N / 2 ^ j : Nat) : Int) := by
  apply floor_eq_of
  · rw [natCast_mul_pow2_neg, intCast_natCast]
    have := mod_mul_pow2_neg_nonneg N j
    grind
  · rw [natCast_mul_pow2_neg, intCast_natCast]
    have := mod_mul_pow2_neg_lt_one N j
    grind

theorem floor_natCast' (n : Nat) : (n : Rat).floor = n := by
  have := Rat.floor_intCast (n : Int); exact_mod_cast this

/-! ## Exactly representable values -/

/-- The magnitudes a `float64` represents exactly: `N * 2 ^ k` with an integer significand
`N < 2 ^ 53` and `-1074 ≤ k ≤ 971` (every finite `float64` decodes to one, `rep_of_decode`). -/
def binary64.Rep (v : Rat) : Prop :=
  ∃ (N : Nat) (k : Int), N < 2 ^ 53 ∧ -1074 ≤ k ∧ k ≤ 971 ∧ v = (N : Rat) * pow2 k

namespace binary64

theorem t_eq : binary64.t = 52 := rfl
theorem w_eq : binary64.w = 11 := rfl
theorem bias_eq : binary64.bias = 1023 := by decide +kernel
theorem emax_eq : binary64.emax = 1023 := by decide +kernel
theorem emin_eq : binary64.emin = -1022 := by decide +kernel

theorem Rep.nonneg {v : Rat} (h : binary64.Rep v) : 0 ≤ v := by
  obtain ⟨N, k, -, -, -, rfl⟩ := h
  exact Rat.mul_nonneg Rat.natCast_nonneg (Format.pow2_nonneg _)

theorem rep_natCast {n : Nat} (h : n < 2 ^ 53) : binary64.Rep (n : Rat) :=
  ⟨n, 0, h, by omega, by omega, by rw [pow2_zero, Rat.mul_one]⟩

theorem rep_zero : binary64.Rep 0 := by
  have := rep_natCast (n := 0) (by decide); simpa using this

/-- The value of a subnormal (or zero) `float64`: `±T * 2 ^ (-1074)`. -/
theorem decode_subnormal (x : w64) (hE : x.toNat / 2 ^ 52 % 2 ^ 11 = 0) :
    binary64.decode x = .finite x.msb (((x.toNat % 2 ^ 52 : Nat) : Rat) * pow2 (-1074)) := by
  unfold Format.decode
  simp only [t_eq, w_eq, emin_eq, hE]
  rw [show (-1022 : Int) - ((52 : Nat) : Int) = -1074 by omega, ite_eq_left trivial,
    ite_eq_right (by decide : ¬ ((0 : Nat) = 2 ^ 11 - 1))]

/-- The finite values of `float64`s are representable. -/
theorem rep_of_decode {x : w64} {s : Bool} {m : Rat} (h : binary64.decode x = .finite s m) :
    binary64.Rep m := by
  have hT : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  have hE : x.toNat / 2 ^ 52 % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  by_cases h0 : x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · rw [decode_subnormal x h0] at h
    cases h
    exact ⟨_, -1074, by omega, by omega, by omega, rfl⟩
  · by_cases h1 : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047
    · unfold Format.decode at h
      simp only [t_eq, w_eq, h1] at h
      by_cases hT0 : x.toNat % 2 ^ 52 = 0 <;> simp [hT0] at h
    · rw [decode_normal x _ _ rfl rfl (by omega) (by omega)] at h
      cases h
      exact ⟨_, _, by omega, by omega, by omega, rfl⟩

theorem msb_of_decode_finite {x : w64} {s : Bool} {m : Rat}
    (h : binary64.decode x = .finite s m) : x.msb = s := by
  unfold Format.decode at h
  simp only at h
  split at h
  · split at h <;> cases h
  · split at h <;> (cases h; rfl)

theorem msb_of_decode_inf {x : w64} {s : Bool} (h : binary64.decode x = .inf s) : x.msb = s := by
  unfold Format.decode at h
  simp only at h
  split at h
  · split at h <;> (cases h; try rfl)
  · split at h <;> cases h

/-- The largest finite magnitude, `MaxFloat64`'s: `(2 ^ 53 - 1) * 2 ^ 971`. -/
theorem Rep.le_max {v : Rat} (h : binary64.Rep v) :
    v ≤ ((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 := by
  obtain ⟨N, k, hN, -, hk, rfl⟩ := h
  have h1 : (N : Rat) ≤ ((2 ^ 53 - 1 : Nat) : Rat) := by exact_mod_cast (show N ≤ 2 ^ 53 - 1 by omega)
  have h2 := pow2_le hk
  have := Rat.mul_le_mul_of_nonneg_right h1 (Format.pow2_nonneg k)
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.natCast_nonneg (a := 2 ^ 53 - 1))
  grind

theorem max_lt : ((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 < pow2 (1023 + 1) := by
  rw [show (1023 + 1 : Int) = ((53 : Nat) : Int) + 971 by omega, pow2_add, pow2_natCast]
  apply Rat.mul_lt_mul_of_pos_right _ (pow2_pos _)
  exact_mod_cast (show 2 ^ 53 - 1 < 2 ^ 53 by decide)

/-- The canonical significand of a positive representable value: at the exponent `e` that
`round` and `encode` compute, `v * 2 ^ (52 - e)` is an integer `M < 2 ^ 53`, normal
(`2 ^ 52 ≤ M`) exactly when `e > -1022` or `M` reaches `2 ^ 52`, and `M * 2 ^ (e - 52) = v`. -/
private theorem rep_canonical {N : Nat} {k : Int} (hN0 : 0 < N) (hN : N < 2 ^ 53) (hk1 : -1074 ≤ k)
    (hk2 : k ≤ 971) :
    ∃ M : Nat, ((N : Rat) * pow2 k) * pow2 (52 - max (floorLog2 ((N : Rat) * pow2 k)) (-1022)) = M ∧
      (M : Rat) * pow2 (max (floorLog2 ((N : Rat) * pow2 k)) (-1022) - 52) = (N : Rat) * pow2 k ∧
      M < 2 ^ 53 ∧
      (M < 2 ^ 52 → max (floorLog2 ((N : Rat) * pow2 k)) (-1022) = -1022) ∧
      max (floorLog2 ((N : Rat) * pow2 k)) (-1022) ≤ 1023 := by
  generalize hp : N.log2 = p
  have hp1 : 2 ^ p ≤ N := hp ▸ Nat.log2_self_le (by omega)
  have hp2 : N < 2 ^ (p + 1) := hp ▸ Nat.lt_log2_self
  have hp52 : p ≤ 52 := by
    have : 2 ^ p < 2 ^ 53 := by omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide)).mp this)
  rw [floorLog2_natCast_mul_pow2 N p k hp1 hp2]
  generalize he : max ((p : Int) + k) (-1022) = e
  have hj : 0 ≤ k + 52 - e := by omega
  obtain ⟨j, hj'⟩ : ∃ j : Nat, (j : Int) = k + 52 - e := ⟨(k + 52 - e).toNat, by omega⟩
  refine ⟨N * 2 ^ j, ?_, ?_, ?_, ?_, by omega⟩
  · rw [Rat.mul_assoc, ← pow2_add, show k + (52 - e) = (j : Int) by omega, pow2_natCast]
    push_cast; rfl
  · rw [show ((N * 2 ^ j : Nat) : Rat) = (N : Rat) * pow2 (j : Int) by rw [pow2_natCast]; push_cast; rfl,
      Rat.mul_assoc, ← pow2_add, show (j : Int) + (e - 52) = k by omega]
  · by_cases hc : -1022 ≤ (p : Int) + k
    · have : j + p = 52 := by omega
      calc N * 2 ^ j < 2 ^ (p + 1) * 2 ^ j := Nat.mul_lt_mul_of_pos_right hp2 (Nat.two_pow_pos _)
        _ = 2 ^ 53 := by rw [← Nat.pow_add]; congr 1; omega
    · have : j + p < 52 := by omega
      calc N * 2 ^ j < 2 ^ (p + 1) * 2 ^ j := Nat.mul_lt_mul_of_pos_right hp2 (Nat.two_pow_pos _)
        _ = 2 ^ (p + 1 + j) := by rw [← Nat.pow_add]
        _ ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) (by omega)
  · intro hM
    rcases Int.lt_or_le ((p : Int) + k) (-1022) with hc | hc'
    · omega
    exfalso
    have : j + p = 52 := by omega
    have : 2 ^ 52 ≤ N * 2 ^ j := by
      calc 2 ^ 52 = 2 ^ p * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
        _ ≤ N * 2 ^ j := Nat.mul_le_mul_right _ hp1
    omega

/-- **Rounding leaves a representable value.** -/
theorem round_rep {v : Rat} (s : Bool) (h : binary64.Rep v) : binary64.round s v = .finite s v := by
  have hmax := max_lt
  have hle := h.le_max
  obtain ⟨N, k, hN, hk1, hk2, rfl⟩ := h
  unfold Format.round
  simp only [t_eq, emin_eq, emax_eq]
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    simp only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
    rw [show (0 : Rat) = ((0 : Nat) : Rat) by rfl, roundHalfEven_natCast]
    simp only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
    rw [ite_eq_left (pow2_pos _)]
  · obtain ⟨M, h1, h2, -, -, -⟩ := rep_canonical h0 hN hk1 hk2
    rw [show ((52 : Nat) : Int) = 52 by rfl, h1, roundHalfEven_natCast, h2, ite_eq_left (by grind)]

theorem decode_pack {x : w64} {s : Bool} {E T : Nat} (hx : x = binary64.pack s E T) (hE : E < 2 ^ 11)
    (hT : T < 2 ^ 52) :
    x.toNat / 2 ^ 52 % 2 ^ 11 = E ∧ x.toNat % 2 ^ 52 = T ∧ x.msb = s := by
  have h : x.toNat = s.toNat * 2 ^ 63 + E * 2 ^ 52 + T := by subst hx; exact pack_toNat s E T hE hT
  have hs : x.msb = s := by subst hx; exact Format.msb_pack _ _ _ _
  refine ⟨?_, ?_, hs⟩ <;> cases s <;> simp only [Bool.toNat_false, Bool.toNat_true] at h <;> omega

/-- **The encoding of a representable value decodes back to it.** -/
theorem encode_rep {v : Rat} (s : Bool) (h : binary64.Rep v) :
    ∃ b, binary64.encode (.finite s v) = some b ∧ binary64.decode b = .finite s v := by
  have hmax := max_lt
  have hle := h.le_max
  obtain ⟨N, k, hN, hk1, hk2, rfl⟩ := h
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    rw [show ((0 : Nat) : Rat) * pow2 k = 0 by simp only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]]
    refine ⟨binary64.pack s 0 0, by cases s <;> decide +kernel, ?_⟩
    obtain ⟨hE, hT, hs⟩ := decode_pack (x := binary64.pack s 0 0) rfl (by decide) (by decide)
    rw [decode_subnormal _ hE, hT, hs]
    simp only [show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  · obtain ⟨M, h1, h2, hM, hsub, htop⟩ := rep_canonical h0 hN hk1 hk2
    generalize he : max (floorLog2 ((N : Rat) * pow2 k)) (-1022) = e at h1 h2 hsub htop
    have henc : binary64.encode (.finite s ((N : Rat) * pow2 k)) =
        some (if M < 2 ^ 52 then binary64.pack s 0 M else binary64.pack s (e + 1023).toNat (M - 2 ^ 52)) := by
      simp only [Format.encode, t_eq, emin_eq, bias_eq]
      rw [he, show ((52 : Nat) : Int) = 52 by rfl, h1, floor_natCast', Int.toNat_natCast]
      split <;> rfl
    refine ⟨_, henc, ?_⟩
    split
    · rename_i hlt
      obtain ⟨hE, hT, hs⟩ := decode_pack (x := binary64.pack s 0 M) rfl (by decide) hlt
      rw [decode_subnormal _ hE, hT, hs, ← h2, hsub hlt]
      rfl
    · rename_i hge
      have he1 : -1022 ≤ e := by omega
      obtain ⟨hE, hT, hs⟩ := decode_pack (x := binary64.pack s (e + 1023).toNat (M - 2 ^ 52)) rfl (by omega) (by omega)
      rw [decode_normal _ _ _ hE hT (by omega) (by omega), hs, ← h2,
        show 2 ^ 52 + (M - 2 ^ 52) = M by omega,
        show (((e + 1023).toNat : Nat) : Int) - 1075 = e - 52 by omega]

theorem decode_of_encodes_rep {v : Rat} {s : Bool} {b : w64} (h : binary64.Rep v)
    (hb : float64Encodes (.finite s v) b) : binary64.decode b = .finite s v := by
  obtain ⟨b', he, hd⟩ := encode_rep s h
  simp only [float64Encodes, Format.encodes, he] at hb
  subst hb; exact hd

/-- `float64Encodes`, decoded: a NaN, an infinity, or a representable value. -/
theorem decode_of_encodes_nan {b : w64} (hb : float64Encodes .nan b) : binary64.decode b = .nan := by
  simpa [float64Encodes, Format.encodes, Format.encode] using hb

theorem decode_of_encodes_inf {s : Bool} {b : w64} (hb : float64Encodes (.inf s) b) :
    binary64.decode b = .inf s := by
  simp only [float64Encodes, Format.encodes, Format.encode, w_eq] at hb
  subst hb
  obtain ⟨hE, hT, hs⟩ := decode_pack (x := binary64.pack s 2047 0) rfl (by decide) (by decide)
  unfold Format.decode
  simp only [t_eq, w_eq, hE, hT, hs]
  simp

/-- The encoding of a decoded value, or of its negation, decodes back to it. -/
theorem decode_of_encodes_neg {x b : w64} (hb : float64Encodes (binary64.decode x).neg b) :
    binary64.decode b = (binary64.decode x).neg := by
  cases hx : binary64.decode x with
  | nan => rw [hx] at hb; exact decode_of_encodes_nan hb
  | inf s => rw [hx] at hb; exact decode_of_encodes_inf hb
  | finite s m => rw [hx] at hb; exact decode_of_encodes_rep (rep_of_decode hx) hb

theorem decode_of_float64Neg {x b : w64} (hb : float64Encodes (float64Neg x) b) :
    binary64.decode b = (binary64.decode x).neg := by
  apply decode_of_encodes_neg
  simpa [float64Neg, Format.neg_unseal, Format.negDef] using hb

/-! ## Closure of the representable values -/

/-- A representable value whose exponent is non-negative is an integer; otherwise its floor and
fractional part are `N / 2 ^ j` and `(N % 2 ^ j) * 2 ^ (-j)`. -/
theorem Rep.floor_cases {v : Rat} (h : binary64.Rep v) :
    ((v.floor : Rat) = v) ∨
      ∃ (N j : Nat), N < 2 ^ 53 ∧ 0 < j ∧ j ≤ 1074 ∧ v = (N : Rat) * pow2 (-(j : Int)) ∧
        v.floor = ((N / 2 ^ j : Nat) : Int) := by
  obtain ⟨N, k, hN, hk1, hk2, rfl⟩ := h
  rcases Int.lt_or_le k 0 with hk | hk
  · obtain ⟨j, hj⟩ : ∃ j : Nat, k = -(j : Int) := ⟨(-k).toNat, by omega⟩
    subst hj
    exact .inr ⟨N, j, hN, by omega, by omega, rfl, floor_natCast_mul_pow2_neg N j⟩
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    left
    rw [pow2_natCast, show (N : Rat) * ((2 ^ j : Nat) : Rat) = ((N * 2 ^ j : Nat) : Rat) by push_cast; rfl,
      floor_natCast']
    rfl

theorem Rep.floor {v : Rat} (h : binary64.Rep v) : binary64.Rep (v.floor : Rat) := by
  rcases h.floor_cases with h' | ⟨N, j, hN, -, -, -, hf⟩
  · rw [h']; exact h
  · rw [hf]
    exact rep_natCast (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hN)

theorem Rep.fract {v : Rat} (h : binary64.Rep v) : binary64.Rep (v - (v.floor : Rat)) := by
  rcases h.floor_cases with h' | ⟨N, j, hN, hj0, hj, hv, hf⟩
  · rw [h', Rat.sub_self]; exact rep_zero
  · rw [hf, hv, natCast_mul_pow2_neg, intCast_natCast]
    refine ⟨N % 2 ^ j, -(j : Int), Nat.lt_of_le_of_lt (Nat.mod_le _ _) hN, by omega, by omega, ?_⟩
    grind

/-- Off the integers, `⌊v⌋ + 1` is `⌈v⌉`, and representable (`v < 2 ^ 52`). -/
theorem Rep.ceil_of_fract_ne {v : Rat} (h : binary64.Rep v) (hv : v - (v.floor : Rat) ≠ 0) :
    v.ceil = v.floor + 1 ∧ binary64.Rep ((v.floor : Rat) + 1) := by
  constructor
  · have h1 : v.ceil ≤ v.floor + 1 := Rat.ceil_le_iff.mpr (Rat.le_of_lt (Rat.lt_floor_add_one v))
    have h2 : v.floor < v.ceil := by
      have a : (v.floor : Rat) < v := by
        have := Rat.floor_le v
        rcases Rat.le_iff_lt_or_eq.mp this with h | h
        · exact h
        · exact absurd (by rw [h, Rat.sub_self]) hv
      have b : v ≤ (v.ceil : Rat) := Rat.le_ceil
      have : (v.floor : Rat) < (v.ceil : Rat) := by grind
      exact_mod_cast this
    omega
  · rcases h.floor_cases with h' | ⟨N, j, hN, hj0, -, -, hf⟩
    · exact absurd (by rw [h', Rat.sub_self]) hv
    · rw [hf, intCast_natCast]
      have h2j : 2 ≤ 2 ^ j := by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hj0; simpa using this
      have : N / 2 ^ j ≤ N / 2 := Nat.div_le_div_left h2j (by decide)
      have := rep_natCast (n := N / 2 ^ j + 1) (by omega)
      push_cast at this
      exact this

/-- On an integer, `⌈v⌉ = ⌊v⌋`. -/
theorem ceil_of_fract_eq {v : Rat} (hv : v - (v.floor : Rat) = 0) : v.ceil = v.floor := by
  have : v = (v.floor : Rat) := by grind
  rw [this, Rat.ceil_intCast, Rat.floor_intCast]

/-! ## The sign bit -/

/-- `decode`'s body, as a function of the sign, the biased exponent and the trailing
significand. -/
def decodeFields (s : Bool) (E T : Nat) : FloatValue :=
  if E = 2 ^ binary64.w - 1 then (if T = 0 then .inf s else .nan)
  else if E = 0 then .finite s (T * pow2 (binary64.emin - binary64.t))
  else .finite s ((2 ^ binary64.t + T) * pow2 (E - binary64.bias - binary64.t))

theorem decode_eq_fields (x : w64) :
    binary64.decode x = decodeFields x.msb (x.toNat / 2 ^ 52 % 2 ^ 11) (x.toNat % 2 ^ 52) := rfl

/-- A bit pattern with the low 63 bits of `x` (its exponent and significand) decodes to `x`'s
value with `y`'s sign bit. -/
theorem decode_of_low_eq {x y : w64}
    (h : x &&& W64 0x7FFFFFFFFFFFFFFF = y &&& W64 0x7FFFFFFFFFFFFFFF) :
    binary64.decode y = (binary64.decode x).withSign y.msb := by
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_and] at h'
  rw [show (W64 0x7FFFFFFFFFFFFFFF).toNat = 2 ^ 63 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod] at h'
  have hE : y.toNat / 2 ^ 52 % 2 ^ 11 = x.toNat / 2 ^ 52 % 2 ^ 11 := by omega
  have hT : y.toNat % 2 ^ 52 = x.toNat % 2 ^ 52 := by omega
  rw [decode_eq_fields y, decode_eq_fields x, hE, hT]
  generalize x.toNat / 2 ^ 52 % 2 ^ 11 = E
  generalize x.toNat % 2 ^ 52 = T
  unfold decodeFields
  by_cases h1 : E = 2 ^ binary64.w - 1
  · by_cases h2 : T = 0
    · simp only [ite_eq_left h1, ite_eq_left h2, FloatValue.withSign]
    · simp only [ite_eq_left h1, ite_eq_right h2, FloatValue.withSign]
  · by_cases h3 : E = 0
    · simp only [ite_eq_right h1, ite_eq_left h3, FloatValue.withSign]
    · simp only [ite_eq_right h1, ite_eq_right h3, FloatValue.withSign]

/-- `Copysign(f, sign)`'s bits: `f`'s low 63 bits, `sign`'s sign bit. -/
theorem decode_copysign (f sign : w64) :
    binary64.decode ((f &&& ~~~(W64 9223372036854775808)) ||| (sign &&& W64 9223372036854775808)) =
      (binary64.decode f).withSign sign.msb := by
  have h1 : f &&& W64 0x7FFFFFFFFFFFFFFF =
      ((f &&& ~~~(W64 9223372036854775808)) ||| (sign &&& W64 9223372036854775808)) &&&
        W64 0x7FFFFFFFFFFFFFFF := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
    generalize f.getLsbD i = a
    generalize sign.getLsbD i = b
    revert a b
    revert i
    decide
  have h2 : ((f &&& ~~~(W64 9223372036854775808)) ||| (sign &&& W64 9223372036854775808)).msb =
      sign.msb := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
    generalize f.getLsbD (64 - 1) = a
    generalize sign.getLsbD (64 - 1) = b
    revert a b
    decide
  rw [decode_of_low_eq h1, h2]

/-- `Abs(x)`'s bits: `x`'s low 63 bits, a clear sign bit. -/
theorem decode_abs (x : w64) :
    binary64.decode (x &&& ~~~(W64 9223372036854775808)) = (binary64.decode x).withSign false := by
  have h1 : x &&& W64 0x7FFFFFFFFFFFFFFF =
      (x &&& ~~~(W64 9223372036854775808)) &&& W64 0x7FFFFFFFFFFFFFFF := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
    generalize x.getLsbD i = a
    revert a
    revert i
    decide
  have h2 : (x &&& ~~~(W64 9223372036854775808)).msb = false := by
    simp only [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_and, BitVec.getLsbD_not]
    generalize x.getLsbD (64 - 1) = a
    revert a
    decide
  rw [decode_of_low_eq h1, h2]

end binary64

end ieee754

/-! ## `trunc`'s bit mask -/

/-- The biased exponent, as `trunc` computes it (`uint(b>>shift)&mask`). -/
theorem exp_field (x : w64) : (x >>> W64 52 &&& W64 2047).toNat = x.toNat / 2 ^ 52 % 2 ^ 11 := by
  rw [BitVec.toNat_and]
  rw [show (W64 2047).toNat = 2 ^ 11 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [show x >>> W64 52 = x >>> (52 : Nat) from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `trunc`'s test `e < 64-12` of `e = E - bias` (an unsigned subtraction): `1023 ≤ E < 1075`. -/
theorem e_val (x : w64) :
    uint.Z ((x >>> W64 52 &&& W64 2047) - W64 1023) < uint.Z (W64 52) ↔
      1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 < 1075 := by
  have h := exp_field x
  have hl : x.toNat / 2 ^ 52 % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  simp only [uint.Z, BitVec.toNat_sub, h]
  rw [show (W64 1023).toNat = 1023 by rfl, show (W64 52).toNat = 52 by rfl]
  omega

/-- `1<<n - 1`, for `n < 64`: the low `n` bits set. -/
theorem low_mask_eq (n : w64) (h : n.toNat < 64) :
    W64 1 <<< n - W64 1 = BitVec.ofNat 64 (2 ^ n.toNat - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hp : 2 ^ n.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
  have hp1 := Nat.two_pow_pos n.toNat
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show W64 1 <<< n = W64 1 <<< n.toNat from rfl,
    BitVec.toNat_shiftLeft, show (W64 1).toNat = 1 by rfl, Nat.shiftLeft_eq, Nat.one_mul,
    Nat.mod_eq_of_lt hp]
  omega

/-- Clearing the low `j` bits is shifting them out and back. -/
theorem clear_low_bv (x : w64) (j : Nat) :
    x &&& ~~~(BitVec.ofNat 64 (2 ^ j - 1)) = (x >>> j) <<< j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
    Nat.testBit_two_pow_sub_one, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
    decide_true, Bool.true_and]
  by_cases hij : i < j
  · simp [hij]
  · simp only [hij, decide_false, Bool.not_false, Bool.true_and]
    rw [show j + (i - j) = i by omega, Bool.and_true]


/-- Clearing the low `j ≤ 52` bits of a `float64`'s bits keeps its sign and exponent and rounds
its trailing significand down to a multiple of `2 ^ j`. -/
theorem clear_low_split (X j : Nat) (hj : j ≤ 52) :
    X / 2 ^ j * 2 ^ j = X / 2 ^ 52 * 2 ^ 52 + X % 2 ^ 52 / 2 ^ j * 2 ^ j := by
  have hP : 2 ^ 52 = 2 ^ (52 - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  have hX : X = X % 2 ^ 52 + (X / 2 ^ 52 * 2 ^ (52 - j)) * 2 ^ j := by
    rw [Nat.mul_assoc, ← hP]; have := Nat.mod_add_div X (2 ^ 52); rw [Nat.mul_comm] at this; omega
  conv => lhs; rw [hX]
  rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.add_mul, Nat.mul_assoc, ← hP]
  omega

/-- **Clearing the low bits is truncation.** `trunc`'s bit mask `b &^ (1<<(52-e) - 1)`, for a
`float64` of exponent `e = E - 1023` in `[0, 52)`, decodes to the truncation of `b`'s value. -/
theorem decode_clear_low (x : w64) (h1 : 1023 ≤ x.toNat / 2 ^ 52 % 2 ^ 11)
    (h2 : x.toNat / 2 ^ 52 % 2 ^ 11 < 1075) :
    binary64.decode (x &&& ~~~(W64 1 <<< (W64 52 - ((x >>> W64 52 &&& W64 2047) - W64 1023)) - W64 1)) =
      (binary64.decode x).trunc := by
  have hef := exp_field x
  generalize hE : x.toNat / 2 ^ 52 % 2 ^ 11 = E at h1 h2 hef
  generalize hn : W64 52 - ((x >>> W64 52 &&& W64 2047) - W64 1023) = n
  have hj : n.toNat = 1075 - E := by
    subst hn
    rw [BitVec.toNat_sub, BitVec.toNat_sub, hef, show (W64 1023).toNat = 1023 by rfl,
      show (W64 52).toNat = 52 by rfl]
    omega
  obtain ⟨j, hjdef⟩ : ∃ j, j = 1075 - E := ⟨_, rfl⟩
  rw [low_mask_eq n (by omega), hj, ← hjdef, clear_low_bv]
  generalize hy : (x >>> j) <<< j = y
  have hyN : y.toNat = x.toNat / 2 ^ j * 2 ^ j := by
    subst hy
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)
  rw [clear_low_split _ j (by omega)] at hyN
  generalize hT : x.toNat % 2 ^ 52 = T at hyN
  have hTlt : T < 2 ^ 52 := by rw [← hT]; exact Nat.mod_lt _ (by decide)
  have hT' : T / 2 ^ j * 2 ^ j ≤ T := Nat.div_mul_le_self _ _
  have hyE : y.toNat / 2 ^ 52 % 2 ^ 11 = E := by omega
  have hyT : y.toNat % 2 ^ 52 = T / 2 ^ j * 2 ^ j := by omega
  have hyx : y.msb = x.msb := by
    have hxl := x.isLt
    have hb : (2 ^ 64 ≤ 2 * y.toNat ↔ 2 ^ 64 ≤ 2 * x.toNat) := by omega
    rw [Bool.eq_iff_iff, BitVec.msb_eq_true_iff_two_mul_ge, BitVec.msb_eq_true_iff_two_mul_ge]
    exact hb
  rw [binary64.decode_normal y E _ hyE hyT (by omega) (by omega),
    binary64.decode_normal x E T hE hT (by omega) (by omega), hyx]
  simp only [FloatValue.trunc]
  rw [show (E : Int) - 1075 = -(j : Int) by omega, floor_natCast_mul_pow2_neg, intCast_natCast]
  have hN : 2 ^ 52 + T / 2 ^ j * 2 ^ j = (2 ^ 52 + T) / 2 ^ j * 2 ^ j := by
    rw [clear_low_split (2 ^ 52 + T) j (by omega), show (2 ^ 52 + T) / 2 ^ 52 = 1 by omega,
      show (2 ^ 52 + T) % 2 ^ 52 = T by omega]
  rw [hN, show (((2 ^ 52 + T) / 2 ^ j * 2 ^ j : Nat) : Rat) = (((2 ^ 52 + T) / 2 ^ j : Nat) : Rat) * ((2 ^ j : Nat) : Rat) by push_cast; rfl,
    Rat.mul_assoc, Rat.mul_comm ((2 ^ j : Nat) : Rat), pow2_neg_natCast_mul, Rat.mul_one]


/-! ## `float64`s by exponent, and comparisons -/

/-- A `float64` by its biased exponent `E`: `±∞` or NaN (`E = 2047`), subnormal or zero (`E = 0`),
or normal. -/
theorem decode_cases (x : w64) :
    (x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 ∧
        (binary64.decode x = .nan ∨ binary64.decode x = .inf x.msb)) ∨
      (x.toNat / 2 ^ 52 % 2 ^ 11 = 0 ∧
        binary64.decode x = .finite x.msb (((x.toNat % 2 ^ 52 : Nat) : Rat) * pow2 (-1074))) ∨
      (1 ≤ x.toNat / 2 ^ 52 % 2 ^ 11 ∧ x.toNat / 2 ^ 52 % 2 ^ 11 ≤ 2046 ∧
        binary64.decode x = .finite x.msb (((2 ^ 52 + x.toNat % 2 ^ 52 : Nat) : Rat) *
          pow2 (((x.toNat / 2 ^ 52 % 2 ^ 11 : Nat) : Int) - 1075))) := by
  have hE : x.toNat / 2 ^ 52 % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
  by_cases h0 : x.toNat / 2 ^ 52 % 2 ^ 11 = 0
  · exact .inr (.inl ⟨h0, binary64.decode_subnormal x h0⟩)
  by_cases h1 : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047
  · refine .inl ⟨h1, ?_⟩
    rw [binary64.decode_eq_fields]
    unfold binary64.decodeFields
    rw [ite_eq_left (by rw [h1]; rfl)]
    by_cases hT : x.toNat % 2 ^ 52 = 0
    · rw [ite_eq_left hT]; exact .inr rfl
    · rw [ite_eq_right hT]; exact .inl rfl
  · exact .inr (.inr ⟨by omega, by omega, binary64.decode_normal x _ _ rfl rfl (by omega) (by omega)⟩)

theorem subnormal_lt_one {T : Nat} (hT : T < 2 ^ 52) : (T : Rat) * pow2 (-1074) < 1 := by
  have h1 : (T : Rat) < ((2 ^ 52 : Nat) : Rat) := by exact_mod_cast hT
  have h2 := Rat.mul_lt_mul_of_pos_right h1 (pow2_pos (-1074))
  have h3 : ((2 ^ 52 : Nat) : Rat) * pow2 (-1074) = pow2 (-1022) := by
    rw [← pow2_natCast, ← pow2_add]; rfl
  have h4 : pow2 (-1022) < 1 := by rw [← pow2_zero]; exact pow2_lt (by decide)
  grind

theorem normal_lt_one_iff {E T : Nat} (hT : T < 2 ^ 52) :
    ((2 ^ 52 + T : Nat) : Rat) * pow2 ((E : Int) - 1075) < 1 ↔ E < 1023 := by
  have hp := pow2_pos ((E : Int) - 1075)
  constructor
  · intro h
    refine Nat.lt_of_not_le fun hE => ?_
    have h1 : ((2 ^ 52 : Nat) : Rat) ≤ ((2 ^ 52 + T : Nat) : Rat) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hp)
    have h3 : ((2 ^ 52 : Nat) : Rat) * pow2 ((E : Int) - 1075) = pow2 ((E : Int) - 1023) := by
      rw [← pow2_natCast, ← pow2_add]; congr 1; omega
    have h4 : 1 ≤ pow2 ((E : Int) - 1023) := by rw [← pow2_zero]; exact pow2_le (by omega)
    grind
  · intro hE
    have h1 : ((2 ^ 52 + T : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast (by omega : 2 ^ 52 + T < 2 ^ 53)
    have h2 := Rat.mul_lt_mul_of_pos_right h1 hp
    have h3 : ((2 ^ 53 : Nat) : Rat) * pow2 ((E : Int) - 1075) = pow2 ((E : Int) - 1022) := by
      rw [← pow2_natCast, ← pow2_add]; congr 1; omega
    have h4 : pow2 ((E : Int) - 1022) ≤ 1 := by rw [← pow2_zero]; exact pow2_le (by omega)
    grind

theorem normal_natCast {E T : Nat} (h : 1075 ≤ E) :
    ((2 ^ 52 + T : Nat) : Rat) * pow2 ((E : Int) - 1075) = (((2 ^ 52 + T) * 2 ^ (E - 1075) : Nat) : Rat) := by
  rw [show (E : Int) - 1075 = ((E - 1075 : Nat) : Int) by omega, pow2_natCast]
  push_cast; rfl

theorem decide_le_and_ne (a b : Rat) : (decide (a ≤ b) && !decide (a = b)) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro ⟨h1, h2⟩
    rcases Rat.le_iff_lt_or_eq.mp h1 with h | h
    · exact h
    · exact absurd h h2
  · intro h; exact ⟨Rat.le_of_lt h, Rat.ne_of_lt h⟩

theorem decode_zero : binary64.decode (W64 0) = .finite false 0 := by decide +kernel
theorem decode_one : binary64.decode (W64 4607182418800017408) = .finite false 1 := by decide +kernel
/-- `MaxFloat64`, the largest finite `float64`: `(2 ^ 53 - 1) * 2 ^ 971`. -/
theorem decode_max : binary64.decode (W64 9218868437227405311) =
    .finite false (((2 ^ 53 - 1 : Nat) : Rat) * pow2 971) := by decide +kernel

/-- `Abs(x) < 1` (as `trunc` tests it): `x`'s biased exponent is below `1023` (NaN and `±∞`
are not below `1`). -/
theorem float64_abs_lt_one (x : w64) :
    (float64Leb (x &&& ~~~W64 9223372036854775808) (W64 4607182418800017408) &&
        !float64Eq (x &&& ~~~W64 9223372036854775808) (W64 4607182418800017408)) =
      decide (x.toNat / 2 ^ 52 % 2 ^ 11 < 1023) := by
  simp only [float64Leb, float64Eq, Format.leb_unseal, Format.eq_unseal, Format.lebDef,
    Format.eqDef, binary64.decode_abs, decode_one]
  have hT : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  rcases decode_cases x with ⟨hE, hd | hd⟩ | ⟨hE, hd⟩ | ⟨hE1, hE2, hd⟩ <;>
    simp only [hd, FloatValue.withSign, signed, Bool.false_eq_true, ite_false]
  · rw [hE]; rfl
  · rw [hE]; rfl
  · rw [hE, decide_le_and_ne, decide_eq_decide.mpr (iff_of_true (subnormal_lt_one hT) (show (0 : Nat) < 1023 by decide))]
  · rw [decide_le_and_ne, decide_eq_decide.mpr (normal_lt_one_iff hT)]

/-- `x == 0` of a finite `x`: its magnitude is zero. -/
theorem float64Eq_zero {x : w64} {s : Bool} {m : Rat} (h : binary64.decode x = .finite s m) :
    float64Eq x (W64 0) = decide (m = 0) := by
  simp only [float64Eq, Format.eq_unseal, Format.eqDef, h, decode_zero, signed]
  cases s
  · rfl
  · simp only [ite_true]
    apply decide_eq_decide.mpr
    constructor <;> intro h <;> grind

/-- `x < 0` of a finite `x`: it is negative and not zero. -/
theorem float64Lt_zero {x : w64} {s : Bool} {m : Rat} (h : binary64.decode x = .finite s m)
    (hm : 0 ≤ m) :
    (float64Leb x (W64 0) && !float64Eq x (W64 0)) = (s && !decide (m = 0)) := by
  rw [float64Eq_zero h]
  simp only [float64Leb, Format.leb_unseal, Format.lebDef, h, decode_zero, signed]
  cases s
  · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
    by_cases h0 : m = 0
    · simp [h0]
    · have : ¬ m ≤ 0 := fun h' => h0 (Rat.le_antisymm h' hm)
      simp [this]
  · simp only [ite_true, Bool.true_and]
    have : -m ≤ 0 := by grind
    simp [this]

/-- `f > MaxFloat64`: `f` is `+∞`. -/
theorem float64_gt_max (f : w64) :
    (float64Leb (W64 9218868437227405311) f && !float64Eq f (W64 9218868437227405311)) =
      decide (binary64.decode f = .inf false) := by
  simp only [float64Leb, float64Eq, Format.leb_unseal, Format.eq_unseal, Format.lebDef,
    Format.eqDef, decode_max]
  cases hf : binary64.decode f with
  | nan => rfl
  | inf s => cases s <;> rfl
  | finite s m =>
    have hle := (binary64.rep_of_decode hf).le_max
    have hm := (binary64.rep_of_decode hf).nonneg
    simp only [signed]
    have hne : FloatValue.finite s m ≠ FloatValue.inf false := fun h => by cases h
    rw [decide_eq_false hne]
    cases s
    · simp only [Bool.false_eq_true, ite_false]
      by_cases h : ((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 ≤ m
      · rw [decide_eq_true (Rat.le_antisymm hle h)]; simp
      · rw [decide_eq_false h]
    · simp only [ite_true, Bool.false_eq_true, ite_false]
      have : ¬ (((2 ^ 53 - 1 : Nat) : Rat) * pow2 971 ≤ -m) := by
        have := Rat.mul_pos (show (0 : Rat) < ((2 ^ 53 - 1 : Nat) : Rat) by decide) (pow2_pos 971)
        grind
      rw [decide_eq_false this]

/-- `IsNaN(x)`: `x` decodes to NaN. -/
theorem float64IsNaN_eq (x : w64) : float64IsNaN x = decide (binary64.decode x = .nan) := by
  simp only [float64IsNaN, Format.isNaN_unseal, Format.isNaNDef]
  cases binary64.decode x <;> rfl


theorem floor_eq_zero {m : Rat} (h0 : 0 ≤ m) (h1 : m < 1) : m.floor = 0 := by
  apply floor_eq_of
  · simpa using h0
  · have : ((0 : Int) : Rat) + 1 = 1 := by rw [Rat.intCast_zero, Rat.zero_add]
    rw [this]; exact h1

/-- `trunc` of a `float64` of magnitude below `1` (biased exponent below `1023`) is
`Copysign(0, x)`, the zero of `x`'s sign. -/
theorem decode_trunc_small (x : w64) (h : x.toNat / 2 ^ 52 % 2 ^ 11 < 1023) :
    binary64.decode ((W64 0 &&& ~~~W64 9223372036854775808) ||| (x &&& W64 9223372036854775808)) =
      (binary64.decode x).trunc := by
  rw [binary64.decode_copysign, decode_zero]
  have hT : x.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  rcases decode_cases x with ⟨hE, -⟩ | ⟨hE, hd⟩ | ⟨hE1, hE2, hd⟩
  · omega
  · rw [hd]
    simp only [FloatValue.withSign, FloatValue.trunc]
    rw [floor_eq_zero (Rat.mul_nonneg Rat.natCast_nonneg (Format.pow2_nonneg _)) (subnormal_lt_one hT)]
    rfl
  · rw [hd]
    simp only [FloatValue.withSign, FloatValue.trunc]
    rw [floor_eq_zero (Rat.mul_nonneg Rat.natCast_nonneg (Format.pow2_nonneg _))
      ((normal_lt_one_iff hT).mpr h)]
    rfl

/-- A `float64` whose biased exponent is at least `1075` (`2 ^ 52` or more in magnitude, `±∞` or
NaN) is its own truncation. -/
theorem decode_trunc_large (x : w64) (h : 1075 ≤ x.toNat / 2 ^ 52 % 2 ^ 11) :
    binary64.decode x = (binary64.decode x).trunc := by
  rcases decode_cases x with ⟨-, hd | hd⟩ | ⟨hE, -⟩ | ⟨-, -, hd⟩
  · rw [hd]; rfl
  · rw [hd]; rfl
  · omega
  · rw [hd]
    simp only [FloatValue.trunc]
    rw [normal_natCast h, floor_natCast', intCast_natCast]


/-- A bit pattern with the exponent all ones and a nonzero trailing significand is a NaN. -/
theorem decode_nan_of_bits (x : w64)
    (hE : x &&& W64 0x7FF0000000000000 = W64 0x7FF0000000000000)
    (hT : ¬ x &&& W64 0xFFFFFFFFFFFFF = W64 0) : binary64.decode x = .nan := by
  have h1 : x >>> W64 52 &&& W64 2047 = W64 2047 := by
    rw [show x >>> W64 52 = x >>> (52 : Nat) from rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h := congrArg (fun v => v.getLsbD (52 + i)) hE
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at h ⊢
    generalize x.getLsbD (52 + i) = a at h ⊢
    revert a
    revert i
    decide
  have hE' : x.toNat / 2 ^ 52 % 2 ^ 11 = 2047 := by
    rw [← exp_field, h1]; rfl
  have hT' : x.toNat % 2 ^ 52 ≠ 0 := by
    intro h0
    apply hT
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (W64 0xFFFFFFFFFFFFF).toNat = 2 ^ 52 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, h0]
    rfl
  rw [binary64.decode_eq_fields]
  unfold binary64.decodeFields
  rw [ite_eq_left (by rw [hE']; rfl), ite_eq_right hT']

/-- `Modf`'s fractional part `Copysign(f - Trunc(f), f)`: the subtraction is exact (the fractional
part of a `float64` is representable), and its sign is `f`'s, also when it is zero. -/
theorem decode_modf_fract {f i d : w64} (hi : binary64.decode i = (binary64.decode f).trunc)
    (hd : float64Encodes (float64Sub f i) d) :
    binary64.decode ((d &&& ~~~W64 9223372036854775808) ||| (f &&& W64 9223372036854775808)) =
      (binary64.decode f).fract := by
  rw [binary64.decode_copysign]
  simp only [float64Sub, Format.sub_unseal, Format.subDef, hi] at hd
  cases hf : binary64.decode f with
  | nan =>
    rw [hf] at hd
    rw [binary64.decode_of_encodes_nan hd]; rfl
  | inf s =>
    rw [hf] at hd
    simp only [FloatValue.trunc, FloatValue.neg, Format.addValue] at hd
    rw [ite_eq_right (by cases s <;> decide)] at hd
    rw [binary64.decode_of_encodes_nan hd]; rfl
  | finite s m =>
    rw [hf] at hd
    have hs := binary64.msb_of_decode_finite hf
    have hrep := binary64.rep_of_decode hf
    have hm := hrep.nonneg
    have hfl := Rat.floor_le m
    simp only [FloatValue.trunc, FloatValue.neg, Format.addValue] at hd
    simp only [FloatValue.withSign, FloatValue.fract, hs]
    split at hd
    · rename_i hr
      have hz : m - (m.floor : Rat) = 0 := by cases s <;> simp only [signed] at hr <;> grind
      rw [binary64.decode_of_encodes_rep binary64.rep_zero hd, hz]
    · rename_i hr
      have hpos : 0 < m - (m.floor : Rat) := by
        rcases Rat.le_iff_lt_or_eq.mp (show 0 ≤ m - (m.floor : Rat) by grind) with h | h
        · exact h
        · exfalso; apply hr; cases s <;> simp only [signed] <;> grind
      have hround : binary64.roundRat (signed s m + signed (!s) (m.floor : Rat)) =
          binary64.round s (m - (m.floor : Rat)) := by
        unfold Format.roundRat
        cases s
        · simp only [signed, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
          have : ¬ (m + -(m.floor : Rat) < 0) := by grind
          simp only [this, decide_false, ite_false]
          congr 1; grind
        · simp only [signed, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
          have : -m + (m.floor : Rat) < 0 := by grind
          simp only [this, decide_true, ite_true]
          congr 1; grind
      rw [hround, binary64.round_rep s hrep.fract] at hd
      rw [binary64.decode_of_encodes_rep hrep.fract hd]


theorem float64Eq_of_nan {x : w64} (y : w64) (h : binary64.decode x = .nan) : float64Eq x y = false := by
  simp only [float64Eq, Format.eq_unseal, Format.eqDef, h]

theorem float64Eq_inf_zero {x : w64} {s : Bool} (h : binary64.decode x = .inf s) :
    float64Eq x (W64 0) = false := by
  simp only [float64Eq, Format.eq_unseal, Format.eqDef, h, decode_zero]

theorem FloatValue.floor_zero (s : Bool) : (FloatValue.finite s 0).floor = .finite s 0 := by
  cases s <;> decide

/-- `floor`'s `d + 1`, of a non-negative `d` whose successor is representable: exact. -/
theorem decode_add_one {d d' : w64} {a : Rat} (hd : binary64.decode d = .finite false a) (ha : 0 ≤ a)
    (hrep : binary64.Rep (a + 1)) (h : float64Encodes (float64Add d (W64 4607182418800017408)) d') :
    binary64.decode d' = .finite false (a + 1) := by
  simp only [float64Add, Format.add_unseal, Format.addDef, hd, decode_one, Format.addValue,
    signed, Bool.false_eq_true, ite_false] at h
  rw [ite_eq_right (by grind)] at h
  unfold Format.roundRat at h
  rw [ite_eq_right (by grind : ¬ a + 1 < 0), decide_eq_false (by grind : ¬ a + 1 < 0),
    binary64.round_rep false hrep] at h
  exact binary64.decode_of_encodes_rep hrep h

end Perennial
