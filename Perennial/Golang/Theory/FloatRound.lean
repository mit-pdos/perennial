/-
Rounding to `float64` between representable bounds, and the exact conversion of small integers.

* `roundHalfEven` is monotone against the integers: an integer below (above) `x` is below
  (above) its rounding (`roundHalfEven_ge`, `roundHalfEven_le`);
* `floorLog2 a` really is `⌊log₂ a⌋` for `a > 0` (`floorLog2_spec`);
* a representable value is a multiple of the spacing `2 ^ j` of the grid at or above
  `2 ^ (j + 52)`, and of the subnormal spacing (`binary64.Rep.grid`);
* **rounding stays between representable bounds** (`round_between`): for representable
  `a ≤ q ≤ b`, `round s q` is a finite, representable `r` with `a ≤ r ≤ b` (rounding is monotone,
  and leaves representable values in place); its signed form for integer bounds,
  `roundRat_between_int`;
* the integers of magnitude at most `2 ^ 53` are representable (`rep_natCast_le`), and the
  conversion of such an integer to `float64` (`ratToFloat64`, `int64ToFloat64`: Go's `float64(n)`)
  decodes to it exactly (`decode_ratToFloat64_int`, `decode_int64ToFloat64`,
  `decode_uint64ToFloat64`); products and exact quotients of naturals up to `2 ^ 53` are exact
  (`float64Mul_natCast`, `float64Div_natCast`);
* **float-to-integer conversions**: `T(x)` of a float whose truncation fits `T` is `T(n)` of the
  untyped integer `n` (`wp_float64_to_integer_inrange`, `float64_to_integer_expr_of_fits`, and
  their `float32` versions), the specs of `int64(x)`, `int(x)` and `uint64(x)` (`wp_float64_to_int64`, `wp_float64_to_int`,
  `wp_float64_to_uint64`), and the truncation
  of `Ceil`'s result (`float64Trunc_ceil`), with `int64(math.Ceil(d.Seconds()))`'s bounds
  (`float64Trunc_ceil_seconds`), and its exact value `⌈d / 10⁹⌉` for `0 ≤ d < 2 ^ 53`
  (`float64Trunc_ceil_seconds_exact`);
* **rounding does not go down past half a spacing** (`round_gt`): a `q` more than `2 ^ (j - 1)`
  above a multiple `a` of `2 ^ j`, where the spacing is at most `2 ^ j`, rounds above `a`; its form
  for a `float64` sum, `float64Add_gt` (`Duration.Seconds` is strictly above `sec` when `nsec ≠ 0`).
-/
module

public import Perennial.Golang.Theory.FloatInt

@[expose] public section

namespace Perennial

open ieee754

namespace ieee754

open binary64

private theorem rle_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c :=
  Rat.not_le.mp (fun h => Rat.not_le.mpr hbc (Rat.le_trans h hab))

private theorem rlt_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Rat.not_le.mp (fun h => Rat.not_le.mpr hab (Rat.le_trans hbc h))

/-! ## Rounding to the nearest integer against the integers -/

/-- An integer at most `x` is at most `x`'s rounding. -/
theorem roundHalfEven_ge {x : Rat} {n : Nat} (h : (n : Rat) ≤ x) : n ≤ roundHalfEven x := by
  have hf : (n : Int) ≤ x.floor := Rat.le_floor_iff.mpr (by rw [intCast_natCast]; exact h)
  unfold roundHalfEven
  simp only
  split <;> omega

/-- An integer at least `x ≥ 0` is at least `x`'s rounding. -/
theorem roundHalfEven_le {x : Rat} {n : Nat} (hx : 0 ≤ x) (h : x ≤ (n : Rat)) :
    roundHalfEven x ≤ n := by
  have hf : x.floor ≤ (n : Int) := by
    have := Rat.floor_monotone h; rwa [floor_natCast'] at this
  have hf0 : (0 : Int) ≤ x.floor := Rat.le_floor_iff.mpr (by simpa using hx)
  unfold roundHalfEven
  simp only
  split
  · omega
  · rename_i hc
    have hlt : x.floor < (n : Int) := by
      rcases Int.lt_or_le x.floor n with h' | h'
      · exact h'
      · exfalso
        have heq : x.floor = n := by omega
        have hxn : x = (n : Rat) := by
          have := Rat.floor_le x
          rw [heq, intCast_natCast] at this
          exact Rat.le_antisymm h this
        apply hc
        left
        rw [heq, intCast_natCast, hxn, Rat.sub_self]
        decide +kernel
    omega

/-! ## `floorLog2` -/

private theorem cross_lt' {X Y Z W : Rat} (hY : 0 < Y) (hW : 0 < W) (h : X * W < Z * Y) :
    X * Y⁻¹ < Z * W⁻¹ := by
  have hp : 0 < Y⁻¹ * W⁻¹ := by
    have := (Rat.mul_lt_mul_left (Rat.inv_pos.mpr hY)).mpr (Rat.inv_pos.mpr hW)
    rwa [Rat.mul_zero] at this
  have hY0 : Y ≠ 0 := (Rat.ne_of_lt hY).symm
  have hW0 : W ≠ 0 := (Rat.ne_of_lt hW).symm
  have e1 : X * Y⁻¹ = (X * W) * (Y⁻¹ * W⁻¹) := by
    rw [Rat.mul_comm Y⁻¹, ← Rat.mul_assoc, Rat.mul_assoc X, Rat.mul_inv_cancel W hW0, Rat.mul_one]
  have e2 : Z * W⁻¹ = (Z * Y) * (Y⁻¹ * W⁻¹) := by
    rw [← Rat.mul_assoc, Rat.mul_assoc Z, Rat.mul_inv_cancel Y hY0, Rat.mul_one]
  rw [e1, e2]
  exact Rat.mul_lt_mul_of_pos_right h hp

private theorem natCast_pos' {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by exact_mod_cast h

/-- `floorLog2 a` is `⌊log₂ a⌋`: `2 ^ floorLog2 a ≤ a < 2 ^ (floorLog2 a + 1)`, for `a > 0`. -/
theorem floorLog2_spec {a : Rat} (ha : 0 < a) :
    pow2 (floorLog2 a) ≤ a ∧ a < pow2 (floorLog2 a + 1) := by
  have hnum : 0 < a.num := by
    have := (Rat.lt_iff 0 a).mp ha
    simpa using this
  generalize hn : a.num.toNat = n
  generalize hd : a.den = d
  have hn0 : n ≠ 0 := by omega
  have hd0 : d ≠ 0 := by rw [← hd]; exact a.den_nz
  have hadef : a = (n : Rat) * (d : Rat)⁻¹ := by
    rw [← Rat.div_def]
    have := Rat.num_divInt_den a
    rw [Rat.divInt_eq_div] at this
    have hnn : (a.num : Rat) = ((n : Int) : Rat) := by rw [← hn, Int.toNat_of_nonneg (by omega)]
    rw [hnn, hd] at this
    rw [← this]
    norm_cast
  generalize hi : n.log2 = i
  generalize hj : d.log2 = j
  have hi1 : 2 ^ i ≤ n := hi ▸ Nat.log2_self_le hn0
  have hi2 : n < 2 ^ (i + 1) := hi ▸ Nat.lt_log2_self
  have hj1 : 2 ^ j ≤ d := hj ▸ Nat.log2_self_le hd0
  have hj2 : d < 2 ^ (j + 1) := hj ▸ Nat.lt_log2_self
  have hlow : pow2 ((i : Int) - j - 1) < a := by
    rw [show (i : Int) - j - 1 = (i : Int) + -((j : Int) + 1) by omega, pow2_add, pow2_natCast,
      pow2_neg_succ, hadef]
    apply cross_lt' (natCast_pos' (Nat.two_pow_pos _)) (natCast_pos' (by omega))
    have : 2 ^ i * d < n * 2 ^ (j + 1) :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj2 (Nat.two_pow_pos _))
        (Nat.mul_le_mul_right _ hi1)
    exact_mod_cast this
  have hhigh : a < pow2 ((i : Int) - j + 1) := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0, show (i : Int) - ((0 : Nat) : Int) + 1 = ((i + 1 : Nat) : Int) by omega,
        pow2_natCast, hadef]
      have hd1 : d = 1 := by have := hj2; rw [hj0] at this; omega
      rw [hd1]
      have : (n : Rat) < ((2 ^ (i + 1) : Nat) : Rat) := by exact_mod_cast hi2
      rw [show ((1 : Nat) : Rat)⁻¹ = 1 by decide +kernel, Rat.mul_one]
      exact this
    · obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [show (i : Int) - j + 1 = ((i + 1 : Nat) : Int) + -((j' : Int) + 1) by omega, pow2_add,
        pow2_natCast, pow2_neg_succ, hadef, ← hj']
      apply cross_lt' (natCast_pos' (by omega)) (natCast_pos' (Nat.two_pow_pos _))
      have : n * 2 ^ j < 2 ^ (i + 1) * d :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hi2 (Nat.two_pow_pos _))
          (Nat.mul_le_mul_left _ hj1)
      exact_mod_cast this
  unfold floorLog2
  simp only
  rw [hn, hd, hi, hj]
  split
  · rename_i hc
    exact ⟨hc, hhigh⟩
  · rename_i hc
    refine ⟨Rat.le_of_lt hlow, ?_⟩
    rw [show (i : Int) - j - 1 + 1 = (i : Int) - j by omega]
    exact Rat.not_le.mp hc

/-! ## Representable values on a grid -/

/-- A representable value is a multiple of `2 ^ j` if it is at least `2 ^ (j + 52)` (its
significand has at most 53 bits), or if `j ≤ -1074` (the subnormal spacing). -/
theorem binary64.Rep.grid {v : Rat} (h : binary64.Rep v) {j : Int}
    (hj : j ≤ -1074 ∨ pow2 (j + 52) ≤ v) : ∃ M : Nat, v = (M : Rat) * pow2 j := by
  obtain ⟨N, k, hN, hk1, -, rfl⟩ := h
  rcases Int.lt_or_le k j with hkj | hkj
  · exfalso
    rcases hj with hj | hj
    · omega
    · have hN' : (N : Rat) < ((2 ^ 53 : Nat) : Rat) := by exact_mod_cast hN
      have h0 : ((2 ^ 53 : Nat) : Rat) * pow2 k = pow2 (((53 : Nat) : Int) + k) := by
        rw [pow2_add, pow2_natCast]
      have h1 : (N : Rat) * pow2 k < pow2 (j + 52) :=
        rlt_le (Rat.mul_lt_mul_of_pos_right hN' (pow2_pos k)) (h0 ▸ pow2_le (by omega))
      exact absurd hj (Rat.not_le.mpr h1)
  · obtain ⟨i, hi⟩ : ∃ i : Nat, (i : Int) = k - j := ⟨(k - j).toNat, by omega⟩
    refine ⟨N * 2 ^ i, ?_⟩
    rw [show k = (i : Int) + j by omega, pow2_add, pow2_natCast, ← Rat.mul_assoc]
    norm_cast

/-! ## Rounding between representable bounds -/

private theorem pow2_cancel (x : Rat) (a b : Int) (h : a + b = 0) : x * pow2 a * pow2 b = x := by
  rw [Rat.mul_assoc, ← pow2_add, h, pow2_zero, Rat.mul_one]

/-- **Rounding stays between representable bounds.** For representable `a ≤ q ≤ b`, `q` rounds
(with either sign) to a finite, representable `r` with `a ≤ r ≤ b`: rounding to nearest is
monotone and leaves representable values in place. -/
theorem round_between (s : Bool) {a q b : Rat} (ha : binary64.Rep a) (hb : binary64.Rep b)
    (h1 : a ≤ q) (h2 : q ≤ b) :
    ∃ r, binary64.round s q = .finite s r ∧ binary64.Rep r ∧ a ≤ r ∧ r ≤ b := by
  by_cases hq : 0 < q
  · obtain ⟨hL1, hL2⟩ := floorLog2_spec hq
    have hmax := binary64.max_lt
    have hbmax := hb.le_max
    unfold Format.round
    simp only [binary64.t_eq, binary64.emin_eq, binary64.emax_eq]
    rw [show ((52 : Nat) : Int) = 52 by rfl]
    generalize hL : floorLog2 q = L at hL1 hL2
    generalize he : max L (-1022) = e
    have he1 : -1022 ≤ e := by omega
    have he2 : L ≤ e := by omega
    have he3 : e = L ∨ e = -1022 := by omega
    generalize hM : roundHalfEven (q * pow2 (52 - e)) = M
    have hP := pow2_pos (52 - e)
    have hu := pow2_pos (e - 52)
    -- `q * 2 ^ (52 - e) < 2 ^ 53`
    have hx53 : q * pow2 (52 - e) ≤ ((2 ^ 53 : Nat) : Rat) := by
      have hqe : q < pow2 (e + 1) := rlt_le hL2 (pow2_le (by omega))
      have := Rat.mul_lt_mul_of_pos_right hqe hP
      rw [← pow2_add, show e + 1 + (52 - e) = ((53 : Nat) : Int) by omega, pow2_natCast] at this
      exact Rat.le_of_lt this
    have hM53 : M ≤ 2 ^ 53 := hM ▸ roundHalfEven_le (Rat.le_of_lt (Rat.mul_pos hq hP)) hx53
    -- the lower bound
    have hlo : a ≤ (M : Rat) * pow2 (e - 52) := by
      by_cases hag : e - 52 ≤ -1074 ∨ pow2 (e - 52 + 52) ≤ a
      · obtain ⟨A, hA⟩ := ha.grid hag
        have hAx : (A : Rat) ≤ q * pow2 (52 - e) := by
          have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt hP)
          rwa [hA, pow2_cancel _ _ _ (by omega)] at this
        have hAM : A ≤ M := hM ▸ roundHalfEven_ge hAx
        rw [hA]
        exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hAM) (Rat.le_of_lt hu)
      · have hag' : ¬ (e - 52 ≤ -1074) := fun h => hag (Or.inl h)
        have hag'' : a < pow2 e := by
          have := Rat.not_le.mp (fun h => hag (Or.inr h))
          rwa [show e - 52 + 52 = e by omega] at this
        have heL : e = L := by omega
        have hx52 : (((2 ^ 52 : Nat) : Rat)) ≤ q * pow2 (52 - e) := by
          have := Rat.mul_le_mul_of_nonneg_right (heL ▸ hL1 : pow2 e ≤ q) (Rat.le_of_lt hP)
          rwa [← pow2_add, show e + (52 - e) = ((52 : Nat) : Int) by omega, pow2_natCast] at this
        have hM52 : 2 ^ 52 ≤ M := hM ▸ roundHalfEven_ge hx52
        have : pow2 e ≤ (M : Rat) * pow2 (e - 52) := by
          have h' := Rat.mul_le_mul_of_nonneg_right
            (show (((2 ^ 52 : Nat) : Rat)) ≤ (M : Rat) by exact_mod_cast hM52) (Rat.le_of_lt hu)
          rwa [← pow2_natCast, ← pow2_add, show ((52 : Nat) : Int) + (e - 52) = e by omega] at h'
        exact Rat.le_of_lt (rlt_le hag'' this)
    -- the upper bound
    have hhi : (M : Rat) * pow2 (e - 52) ≤ b := by
      by_cases hbg : e - 52 ≤ -1074 ∨ pow2 (e - 52 + 52) ≤ b
      · obtain ⟨B, hB⟩ := hb.grid hbg
        have hxB : q * pow2 (52 - e) ≤ (B : Rat) := by
          have := Rat.mul_le_mul_of_nonneg_right h2 (Rat.le_of_lt hP)
          rwa [hB, pow2_cancel _ _ _ (by omega)] at this
        have hMB : M ≤ B := hM ▸ roundHalfEven_le (Rat.le_of_lt (Rat.mul_pos hq hP)) hxB
        rw [hB]
        exact Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hMB) (Rat.le_of_lt hu)
      · exfalso
        have hbg' : ¬ (e - 52 ≤ -1074) := fun h => hbg (Or.inl h)
        have hbe : b < pow2 e := by
          have := Rat.not_le.mp (fun h => hbg (Or.inr h))
          rwa [show e - 52 + 52 = e by omega] at this
        have heL : e = L := by omega
        have := Rat.le_trans (heL ▸ hL1 : pow2 e ≤ q) h2
        exact absurd hbe (Rat.not_lt.mpr this)
    have hfin : (M : Rat) * pow2 (e - 52) < pow2 (1023 + 1) :=
      rle_lt (Rat.le_trans hhi hbmax) hmax
    simp only [hfin, ↓reduceIte]
    refine ⟨_, rfl, ?_, hlo, hhi⟩
    -- the rounded value is representable
    rcases Nat.lt_or_ge M (2 ^ 53) with hM | hM
    · refine ⟨M, e - 52, hM, by omega, ?_, rfl⟩
      rcases he3 with heL | he'
      · have hLq : pow2 e < pow2 (1023 + 1) :=
          rle_lt (heL ▸ hL1 : pow2 e ≤ q) (rle_lt (Rat.le_trans h2 hbmax) hmax)
        have := pow2_lt_pow2_iff.mp hLq
        omega
      · omega
    · have hMe : M = 2 ^ 53 := by omega
      have hr : (M : Rat) * pow2 (e - 52) = pow2 (e + 1) := by
        rw [hMe, ← pow2_natCast, ← pow2_add, show ((53 : Nat) : Int) + (e - 52) = e + 1 by omega]
      have := pow2_lt_pow2_iff.mp (hr ▸ hfin)
      refine ⟨2 ^ 52, e - 51, by decide, by omega, by omega, ?_⟩
      rw [hr, ← pow2_natCast, ← pow2_add, show ((52 : Nat) : Int) + (e - 51) = e + 1 by omega]
  · have ha0 := ha.nonneg
    have hq0 : q = 0 := Rat.le_antisymm (Rat.not_lt.mp hq) (Rat.le_trans ha0 h1)
    subst hq0
    have ha' : a = 0 := Rat.le_antisymm h1 ha0
    subst ha'
    exact ⟨0, round_rep s rep_zero, rep_zero, Rat.le_refl, h2⟩

/-! ## Integers -/

/-- The integers of magnitude at most `2 ^ 53` are representable. -/
theorem rep_natCast_le {n : Nat} (h : n ≤ 2 ^ 53) : binary64.Rep (n : Rat) := by
  rcases Nat.lt_or_ge n (2 ^ 53) with h' | h'
  · exact rep_natCast h'
  · have hn : n = 2 ^ 52 * 2 ^ 1 := by omega
    refine ⟨2 ^ 52, ((1 : Nat) : Int), by decide, by omega, by omega, ?_⟩
    rw [pow2_natCast, hn]
    norm_cast

private theorem natAbs_cast_of_nonneg {n : Int} (h : 0 ≤ n) : ((n.natAbs : Nat) : Rat) = (n : Rat) := by
  rw [← intCast_natCast, Int.natAbs_of_nonneg h]

private theorem natAbs_cast_of_nonpos {n : Int} (h : n ≤ 0) :
    ((n.natAbs : Nat) : Rat) = -(n : Rat) := by
  rw [← intCast_natCast, Int.ofNat_natAbs_of_nonpos h]
  push_cast; rfl

/-- `signed` of an integer's sign and magnitude is the integer. -/
theorem signed_natAbs (n : Int) : signed (decide (n < 0)) (n.natAbs : Rat) = (n : Rat) := by
  unfold signed
  by_cases h : n < 0
  · rw [decide_eq_true h]
    simp only [↓reduceIte]
    rw [natAbs_cast_of_nonpos (by omega), Rat.neg_neg]
  · rw [decide_eq_false h]
    exact natAbs_cast_of_nonneg (by omega)

/-- **The rounding of an integer of magnitude at most `2 ^ 53` is exact.** -/
theorem roundRat_int {n : Int} (h : n.natAbs ≤ 2 ^ 53) :
    binary64.roundRat (n : Rat) = .finite (decide (n < 0)) (n.natAbs : Rat) := by
  unfold Format.roundRat
  have hs : decide ((n : Rat) < 0) = decide (n < 0) := by
    by_cases hn : n < 0
    · rw [decide_eq_true hn, decide_eq_true (by exact_mod_cast hn)]
    · rw [decide_eq_false hn, decide_eq_false (by exact_mod_cast hn)]
  have hm : (if (n : Rat) < 0 then -(n : Rat) else (n : Rat)) = (n.natAbs : Rat) := by
    split
    · rename_i hc
      rw [natAbs_cast_of_nonpos (by have : n < 0 := by exact_mod_cast hc
                                    omega)]
    · rename_i hc
      rw [natAbs_cast_of_nonneg (by have : ¬ n < 0 := fun h' => hc (by exact_mod_cast h')
                                    omega)]
  rw [hs, hm]
  exact round_rep _ (rep_natCast_le h)

/-- **`float64(n)` of an integer of magnitude at most `2 ^ 53` is exactly `n`.** -/
theorem decode_ratToFloat64_int {n : Int} (h : n.natAbs ≤ 2 ^ 53) :
    binary64.decode (ratToFloat64 (n : Rat)) = .finite (decide (n < 0)) (n.natAbs : Rat) := by
  have hconst : binary64.ofConst (n : Rat) = .finite (decide (n < 0)) (n.natAbs : Rat) := by
    rw [Format.ofConst_unseal]
    unfold Format.ofConstDef
    rw [roundRat_int h]
    split
    · rename_i hc
      simp only [FloatValue.finite.injEq] at hc
      obtain ⟨h1, h2⟩ := hc
      have h0 : n.natAbs = 0 := by exact_mod_cast h2
      have : n < 0 := of_decide_eq_true h1
      omega
    · rfl
  obtain ⟨b, he, hd⟩ := encode_rep (decide (n < 0)) (rep_natCast_le h)
  unfold ratToFloat64
  rw [hconst, he]
  exact hd

/-- `float64(v)` of an `int64` `v` with `|v| ≤ 2 ^ 53` is exactly `v`. -/
theorem decode_int64ToFloat64 {v : w64} (h : v.toInt.natAbs ≤ 2 ^ 53) :
    binary64.decode (int64ToFloat64 v) = .finite (decide (v.toInt < 0)) (v.toInt.natAbs : Rat) :=
  decode_ratToFloat64_int h

/-- `float64(v)` of a `uint64` `v ≤ 2 ^ 53` is exactly `v`. -/
theorem decode_uint64ToFloat64 {v : w64} (h : v.toNat ≤ 2 ^ 53) :
    binary64.decode (uint64ToFloat64 v) = .finite false (v.toNat : Rat) := by
  have := decode_ratToFloat64_int (n := (v.toNat : Int)) (by simpa using h)
  rw [intCast_natCast, decide_eq_false (by omega), Int.natAbs_natCast] at this
  exact this

/-- **A product of naturals is exact** when it is at most `2 ^ 53`. -/
theorem float64Mul_natCast {x y z : w64} {a b : Nat}
    (hx : binary64.decode x = .finite false (a : Rat)) (hy : binary64.decode y = .finite false (b : Rat))
    (hz : float64Encodes (float64Mul x y) z) (h : a * b ≤ 2 ^ 53) :
    binary64.decode z = .finite false ((a * b : Nat) : Rat) := by
  unfold float64Mul at hz
  rw [Format.mul_unseal] at hz
  unfold Format.mulDef at hz
  rw [hx, hy] at hz
  simp only at hz
  have hr := rep_natCast_le h
  rw [← Rat.natCast_mul, round_rep _ hr] at hz
  exact decode_of_encodes_rep hr hz

/-- **A quotient of naturals is exact** when the divisor divides and the quotient is at most
`2 ^ 53`. -/
theorem float64Div_natCast {x y z : w64} {b q : Nat} (hb : b ≠ 0)
    (hx : binary64.decode x = .finite false ((q * b : Nat) : Rat))
    (hy : binary64.decode y = .finite false (b : Rat))
    (hz : float64Encodes (float64Div x y) z) (h : q ≤ 2 ^ 53) :
    binary64.decode z = .finite false (q : Rat) := by
  have hb' : (b : Rat) ≠ 0 := by exact_mod_cast hb
  unfold float64Div at hz
  rw [Format.div_unseal] at hz
  unfold Format.divDef at hz
  rw [hx, hy] at hz
  simp only [hb', ↓reduceIte] at hz
  have hr := rep_natCast_le h
  rw [Rat.natCast_mul, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hb', Rat.mul_one,
    round_rep _ hr] at hz
  exact decode_of_encodes_rep hr hz

/-- **Rounding between integers.** A rational between two integers `lo ≤ hi` of the same sign
(`0 ≤ lo` or `hi ≤ 0`), each of magnitude at most `2 ^ 53`, rounds to a finite, representable
value between them. -/
theorem roundRat_between_int {lo hi : Int} {q : Rat} (hlo : lo.natAbs ≤ 2 ^ 53)
    (hhi : hi.natAbs ≤ 2 ^ 53) (hs : 0 ≤ lo ∨ hi ≤ 0) (h1 : (lo : Rat) ≤ q) (h2 : q ≤ (hi : Rat)) :
    ∃ s m, binary64.roundRat q = .finite s m ∧ binary64.Rep m ∧
      (lo : Rat) ≤ signed s m ∧ signed s m ≤ (hi : Rat) := by
  unfold Format.roundRat
  by_cases hq : q < 0
  · have hlo0 : lo < 0 := by
      have : (lo : Rat) < 0 := rle_lt h1 hq
      exact_mod_cast this
    have hhi0 : hi ≤ 0 := by omega
    simp only [hq, ↓reduceIte]
    have ha : ((hi.natAbs : Nat) : Rat) ≤ -q := by
      rw [natAbs_cast_of_nonpos hhi0]; exact Rat.neg_le_neg h2
    have hb : -q ≤ ((lo.natAbs : Nat) : Rat) := by
      rw [natAbs_cast_of_nonpos (by omega)]; exact Rat.neg_le_neg h1
    obtain ⟨r, hr, hrep, hr1, hr2⟩ := round_between true (rep_natCast_le hhi) (rep_natCast_le hlo) ha hb
    refine ⟨true, r, hr, hrep, ?_, ?_⟩ <;> unfold signed <;> simp only [ite_true]
    · rw [natAbs_cast_of_nonpos (by omega)] at hr2
      have := Rat.neg_le_neg hr2; rwa [Rat.neg_neg] at this
    · rw [natAbs_cast_of_nonpos hhi0] at hr1
      have := Rat.neg_le_neg hr1; rwa [Rat.neg_neg] at this
  · simp only [hq, ↓reduceIte]
    have hq0 : 0 ≤ q := Rat.not_lt.mp hq
    rcases hs with hs | hs
    · have ha : ((lo.natAbs : Nat) : Rat) ≤ q := by rw [natAbs_cast_of_nonneg hs]; exact h1
      have hhi0 : 0 ≤ hi := by
        have : (0 : Rat) ≤ (hi : Rat) := Rat.le_trans hq0 h2
        exact_mod_cast this
      have hb : q ≤ ((hi.natAbs : Nat) : Rat) := by rw [natAbs_cast_of_nonneg hhi0]; exact h2
      obtain ⟨r, hr, hrep, hr1, hr2⟩ := round_between false (rep_natCast_le hlo) (rep_natCast_le hhi) ha hb
      refine ⟨false, r, hr, hrep, ?_, ?_⟩ <;> unfold signed <;> simp only [Bool.false_eq_true, ite_false]
      · rwa [natAbs_cast_of_nonneg hs] at hr1
      · rwa [natAbs_cast_of_nonneg hhi0] at hr2
    · have hq' : q = 0 := Rat.le_antisymm (Rat.le_trans h2 (by exact_mod_cast hs)) hq0
      subst hq'
      refine ⟨false, 0, round_rep false rep_zero, rep_zero, ?_, ?_⟩ <;> unfold signed <;>
        simp only [Bool.false_eq_true, ite_false]
      · exact h1
      · exact h2

theorem signed_zero (s : Bool) : signed s 0 = 0 := by
  cases s <;> simp [signed]

/-- **A sum rounded between integers.** If the exact sum of two finite `float64`s lies between
two integers `lo ≤ hi` of the same sign, each of magnitude at most `2 ^ 53`, so does the value of
their `float64` sum (which is finite). -/
theorem float64Add_between_int {x y f : w64} {sx sy : Bool} {mx my : Rat}
    (hx : binary64.decode x = .finite sx mx) (hy : binary64.decode y = .finite sy my)
    (hf : float64Encodes (float64Add x y) f) {lo hi : Int} (hlo : lo.natAbs ≤ 2 ^ 53)
    (hhi : hi.natAbs ≤ 2 ^ 53) (hs : 0 ≤ lo ∨ hi ≤ 0)
    (h1 : (lo : Rat) ≤ signed sx mx + signed sy my) (h2 : signed sx mx + signed sy my ≤ (hi : Rat)) :
    ∃ s m, binary64.decode f = .finite s m ∧ (lo : Rat) ≤ signed s m ∧ signed s m ≤ (hi : Rat) := by
  unfold float64Add at hf
  rw [Format.add_unseal] at hf
  unfold Format.addDef at hf
  rw [hx, hy] at hf
  simp only [Format.addValue] at hf
  split at hf
  · rename_i h0
    refine ⟨sx && sy, 0, decode_of_encodes_rep rep_zero hf, ?_, ?_⟩ <;> rw [signed_zero, ← h0]
    · exact h1
    · exact h2
  · obtain ⟨s, m, hr, hrep, hm1, hm2⟩ := roundRat_between_int hlo hhi hs h1 h2
    rw [hr] at hf
    exact ⟨s, m, decode_of_encodes_rep hrep hf, hm1, hm2⟩

/-! ## Rounding strictly above a grid point -/

/-- A rational more than half above an integer `n` rounds to at least `n + 1`. -/
theorem roundHalfEven_gt_half {x : Rat} {n : Nat} (h : (n : Rat) + 1 / 2 < x) :
    n + 1 ≤ roundHalfEven x := by
  have hn : (n : Rat) ≤ x := by
    have : (0 : Rat) ≤ 1 / 2 := by decide +kernel
    grind
  have hf : (n : Int) ≤ x.floor := Rat.le_floor_iff.mpr (by rw [intCast_natCast]; exact hn)
  unfold roundHalfEven
  simp only
  by_cases hfn : x.floor = (n : Int)
  · split
    · rename_i hc
      exfalso
      rw [hfn, intCast_natCast] at hc
      have h2 : (1 : Rat) / 2 < x - (n : Rat) := by grind
      rcases hc with hc | ⟨hc, -⟩
      · exact Rat.not_lt.mpr (Rat.le_of_lt h2) hc
      · rw [hc] at h2; exact Rat.lt_irrefl h2
    · omega
  · split <;> omega

/-- **Rounding to nearest does not round down past half a spacing.** If `q` is more than
`2 ^ (j - 1)` above `a = A * 2 ^ j` (a point of the grid of spacing `2 ^ j`, `j ≥ -1074`) and
below `2 ^ (j + 53)` (where the format's spacing is at most `2 ^ j`), its rounding is above
`a`. -/
theorem round_gt (s : Bool) {q : Rat} {A : Nat} {j : Int} (hj : -1074 ≤ j)
    (h1 : (A : Rat) * pow2 j + pow2 (j - 1) < q) (h2 : q < pow2 (j + 53)) {r : Rat}
    (hr : binary64.round s q = .finite s r) : (A : Rat) * pow2 j < r := by
  have hq : 0 < q := by
    have := pow2_pos (j - 1)
    have : (0 : Rat) ≤ (A : Rat) * pow2 j := Rat.mul_nonneg Rat.natCast_nonneg (Format.pow2_nonneg _)
    grind
  obtain ⟨hL1, hL2⟩ := floorLog2_spec hq
  unfold Format.round at hr
  simp only [binary64.t_eq, binary64.emin_eq, binary64.emax_eq] at hr
  rw [show ((52 : Nat) : Int) = 52 by rfl] at hr
  generalize hL : floorLog2 q = L at hL1 hL2 hr
  have hLj : L < j + 53 := pow2_lt_pow2_iff.mp (rle_lt hL1 h2)
  generalize he : max L (-1022) = e at hr
  obtain ⟨k, hk⟩ : ∃ k : Nat, (k : Int) = j + 52 - e := ⟨(j + 52 - e).toNat, by omega⟩
  generalize hM : roundHalfEven (q * pow2 (52 - e)) = M at hr
  split at hr
  · simp only [FloatValue.finite.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have hP := pow2_pos (52 - e)
    have hu := pow2_pos (e - 52)
    have hjk : pow2 j * pow2 (52 - e) = ((2 ^ k : Nat) : Rat) := by
      rw [← pow2_add, ← pow2_natCast, hk]; congr 1; omega
    have hhalf : 2 * pow2 (j - 1) = pow2 j := by
      rw [← pow2_succ]; congr 1; omega
    -- the scaled value is more than half above `A * 2 ^ k`
    have hX : ((A : Nat) : Rat) * ((2 ^ k : Nat) : Rat) + ((2 ^ k : Nat) : Rat) / 2 <
        q * pow2 (52 - e) := by
      have h := Rat.mul_lt_mul_of_pos_right h1 hP
      have e1 : ((A : Rat) * pow2 j + pow2 (j - 1)) * pow2 (52 - e) =
          (A : Rat) * ((2 ^ k : Nat) : Rat) + ((2 ^ k : Nat) : Rat) / 2 := by
        rw [← hjk, ← hhalf]; grind
      rwa [e1] at h
    have hM1 : A * 2 ^ k + 1 ≤ M := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        have : ((A : Nat) : Rat) + 1 / 2 < q * pow2 (52 - e) := by
          have h' : ((2 ^ 0 : Nat) : Rat) = 1 := by decide
          rw [h'] at hX; grind
        have := hM ▸ roundHalfEven_gt_half this
        simp only [Nat.pow_zero, Nat.mul_one]
        omega
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have h2k : ((2 ^ (k' + 1) : Nat) : Rat) = 2 * ((2 ^ k' : Nat) : Rat) := by
          rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul, Rat.natCast_ofNat]
        have : ((A * 2 ^ (k' + 1) + 2 ^ k' : Nat) : Rat) ≤ q * pow2 (52 - e) := by
          rw [h2k] at hX
          rw [Rat.natCast_add, Rat.natCast_mul, h2k]
          grind
        have := hM ▸ roundHalfEven_ge this
        have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
        omega
    have hMr : (((A * 2 ^ k : Nat) : Rat) + 1) * pow2 (e - 52) ≤ (M : Rat) * pow2 (e - 52) :=
      Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast hM1) (Rat.le_of_lt hu)
    have hAj : (A : Rat) * pow2 j = ((A * 2 ^ k : Nat) : Rat) * pow2 (e - 52) := by
      rw [show j = (k : Int) + (e - 52) by omega, pow2_add, pow2_natCast, Rat.natCast_mul,
        Rat.mul_assoc]
    rw [hAj]
    grind
  · cases hr

/-- **A sum above an integer by more than half the spacing there.** If the exact sum `S` of two
finite `float64`s is more than `2 ^ (j - 1)` above `A * 2 ^ j` (`j ≥ -1074`), below `2 ^ (j + 53)`,
and at most an integer `B ≤ 2 ^ 53`, the value of their `float64` sum is above `A * 2 ^ j`. -/
theorem float64Add_gt {x y f : w64} {sx sy : Bool} {mx my : Rat}
    (hx : binary64.decode x = .finite sx mx) (hy : binary64.decode y = .finite sy my)
    (hf : float64Encodes (float64Add x y) f) {A B : Nat} {j : Int} (hj : -1074 ≤ j)
    (hB : B ≤ 2 ^ 53)
    (h1 : (A : Rat) * pow2 j + pow2 (j - 1) < signed sx mx + signed sy my)
    (h2 : signed sx mx + signed sy my < pow2 (j + 53))
    (h3 : signed sx mx + signed sy my ≤ (B : Rat)) :
    ∃ s m, binary64.decode f = .finite s m ∧ (A : Rat) * pow2 j < signed s m := by
  have hS : 0 < signed sx mx + signed sy my := by
    have := pow2_pos (j - 1)
    have : (0 : Rat) ≤ (A : Rat) * pow2 j := Rat.mul_nonneg Rat.natCast_nonneg (Format.pow2_nonneg _)
    grind
  unfold float64Add at hf
  rw [Format.add_unseal] at hf
  unfold Format.addDef at hf
  rw [hx, hy] at hf
  simp only [Format.addValue] at hf
  split at hf
  · rename_i h0
    exfalso
    rw [← h0] at hS
    exact Rat.lt_irrefl hS
  · unfold Format.roundRat at hf
    have hn : ¬ (signed sx mx + signed sy my < 0) := Rat.not_lt.mpr (Rat.le_of_lt hS)
    simp only [hn, decide_false, ↓reduceIte] at hf
    obtain ⟨r, hr, hrep, -, -⟩ :=
      round_between false rep_zero (rep_natCast_le hB) (Rat.le_of_lt hS) h3
    rw [hr] at hf
    refine ⟨false, r, decode_of_encodes_rep hrep hf, ?_⟩
    exact round_gt false hj h1 h2 hr

end ieee754


/-! ## Float-to-integer conversions

`T(x)` of a `float64` (`float32`) `x` to an integer type `T` steps
(`go.convert_float64_to_integer`) to `T(n)` of the untyped integer `n` when `x` is finite and its
truncation toward zero `n` (`float64Trunc x = some n`) is a value of `T` (`go.integerBounds`), and
to an arbitrary value of `T` otherwise. `wp_auto` takes that step and leaves its `if`;
`float64_to_integer_expr_of_fits` rewrites it in range, and `wp_float64_to_int64` is the spec of
the whole `if` at `int64`. -/

theorem float64Trunc_of_decode {x : w64} {s : Bool} {m : Rat}
    (h : binary64.decode x = .finite s m) :
    float64Trunc x = some (if s then -m.floor else m.floor) := by
  simp [float64Trunc, h]

theorem float32Trunc_of_decode {x : w32} {s : Bool} {m : Rat}
    (h : binary32.decode x = .finite s m) :
    float32Trunc x = some (if s then -m.floor else m.floor) := by
  simp [float32Trunc, h]

namespace go

theorem integerBounds_int64 : go.integerBounds go.int64 = (-2 ^ 63, 2 ^ 63 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64]
theorem integerBounds_int : go.integerBounds go.int = (-2 ^ 63, 2 ^ 63 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64, go.int]
theorem integerBounds_int32 : go.integerBounds go.int32 = (-2 ^ 31, 2 ^ 31 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32]
theorem integerBounds_int16 : go.integerBounds go.int16 = (-2 ^ 15, 2 ^ 15 - 1) := by
  simp [go.integerBounds, go.int8, go.int16]
theorem integerBounds_int8 : go.integerBounds go.int8 = (-2 ^ 7, 2 ^ 7 - 1) := by
  simp [go.integerBounds]
theorem integerBounds_uint64 : go.integerBounds go.uint64 = (0, 2 ^ 64 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64, go.int, go.uint8, go.uint16,
    go.uint32, go.uint64]
theorem integerBounds_uint : go.integerBounds go.uint = (0, 2 ^ 64 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64, go.int, go.uint8, go.uint16,
    go.uint32, go.uint64, go.uint]
theorem integerBounds_uintptr : go.integerBounds go.uintptr = (0, 2 ^ 64 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64, go.int, go.uint8, go.uint16,
    go.uint32, go.uint64, go.uint, go.uintptr]
theorem integerBounds_uint32 : go.integerBounds go.uint32 = (0, 2 ^ 32 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64, go.int, go.uint8, go.uint16,
    go.uint32]
theorem integerBounds_uint16 : go.integerBounds go.uint16 = (0, 2 ^ 16 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64, go.int, go.uint8, go.uint16]
theorem integerBounds_uint8 : go.integerBounds go.uint8 = (0, 2 ^ 8 - 1) := by
  simp [go.integerBounds, go.int8, go.int16, go.int32, go.int64, go.int, go.uint8]

end go

section convert
variable [GooseExts] [GoGlobalContext]

/-- The step of `T(x)` (`go.convert_float64_to_integer`) for an `x` whose truncation `n` is a
value of `T`: `T(n)` of the untyped integer `n`. -/
theorem float64_to_integer_expr_of_fits {t : go.GoType} {v : w64} {n : Int}
    (h : float64Trunc v = some n) (hlo : (go.integerBounds t).1 ≤ n)
    (hhi : n ≤ (go.integerBounds t).2) :
    (if (float64Trunc v).any (fun n => (go.integerBounds t).1 ≤ n ∧ n ≤ (go.integerBounds t).2) then
        App (Val (GoInstruction (Convert go.untypedInt t))) #((float64Trunc v).getD 0)
      else App (Val (GoInstruction (Convert go.uint64 t))) ArbitraryInt : Expr) =
      App (Val (GoInstruction (Convert go.untypedInt t))) #n := by
  simp [h, hlo, hhi]

theorem float32_to_integer_expr_of_fits {t : go.GoType} {v : w32} {n : Int}
    (h : float32Trunc v = some n) (hlo : (go.integerBounds t).1 ≤ n)
    (hhi : n ≤ (go.integerBounds t).2) :
    (if (float32Trunc v).any (fun n => (go.integerBounds t).1 ≤ n ∧ n ≤ (go.integerBounds t).2) then
        App (Val (GoInstruction (Convert go.untypedInt t))) #((float32Trunc v).getD 0)
      else App (Val (GoInstruction (Convert go.uint64 t))) ArbitraryInt : Expr) =
      App (Val (GoInstruction (Convert go.untypedInt t))) #n := by
  simp [h, hlo, hhi]

end convert

section wp
open Iris Iris.BI Iris.ProgramLogic
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]
variable {s : Stuckness} {E : CoPset}

/-- **`T(x)` of a float in range** (`T` any integer type): when the truncation `n` of `x`
is a value of `T`, `T(x)` is `T(n)` of the untyped integer `n` (for instance `#(W64 n)` at
`int64`). For use before `wp_auto` takes the conversion's step (after it, rewrite with
`float64_to_integer_expr_of_fits`). -/
theorem wp_float64_to_integer_inrange (t : go.GoType) [go.IsInteger t] {v : w64} {n : Int}
    (h : float64Trunc v = some n) (hlo : (go.integerBounds t).1 ≤ n)
    (hhi : n ≤ (go.integerBounds t).2) (Φ : val → IProp GF) :
    WP (App (Val (GoInstruction (Convert go.untypedInt t))) (Val #n)) @ s; E {{ Φ }} ⊢
      WP (App (Val (GoInstruction (Convert go.float64 t))) (Val #v)) @ s; E {{ Φ }} := by
  have hstep := go.tagged_steps _ _ _ _ (go.convert_float64_to_integer t v)
  rw [float64_to_integer_expr_of_fits h hlo hhi] at hstep
  have hw := (pure_wp_go_step_det (Convert go.float64 t) #v _).pure_wp_wp s E Φ [] (by simp)
  simp only [EctxItemLanguage.fill_nil] at hw
  iintro H
  iapply hw
  inext
  iintro _
  iexact H

theorem wp_float32_to_integer_inrange (t : go.GoType) [go.IsInteger t] {v : w32} {n : Int}
    (h : float32Trunc v = some n) (hlo : (go.integerBounds t).1 ≤ n)
    (hhi : n ≤ (go.integerBounds t).2) (Φ : val → IProp GF) :
    WP (App (Val (GoInstruction (Convert go.untypedInt t))) (Val #n)) @ s; E {{ Φ }} ⊢
      WP (App (Val (GoInstruction (Convert go.float32 t))) (Val #v)) @ s; E {{ Φ }} := by
  have hstep := go.tagged_steps _ _ _ _ (go.convert_float32_to_integer t v)
  rw [float32_to_integer_expr_of_fits h hlo hhi] at hstep
  have hw := (pure_wp_go_step_det (Convert go.float32 t) #v _).pure_wp_wp s E Φ [] (by simp)
  simp only [EctxItemLanguage.fill_nil] at hw
  iintro H
  iapply hw
  inext
  iintro _
  iexact H

/-- **`int64(x)` of a `float64`**, the expression `wp_auto` leaves after the conversion's step:
some `int64`, which is the truncation `n` of `x` whenever `n` fits. Use as
`wp_apply wp_float64_to_int64 as %i Hi`. -/
theorem wp_float64_to_int64 (v : w64) :
    {{ (True : IProp GF) }}
      (if (float64Trunc v).any
          (fun n => (go.integerBounds go.int64).1 ≤ n ∧ n ≤ (go.integerBounds go.int64).2) then
        App (Val (GoInstruction (Convert go.untypedInt go.int64))) #((float64Trunc v).getD 0)
      else App (Val (GoInstruction (Convert go.uint64 go.int64))) ArbitraryInt : Expr) @ s; E
    {{ (x : w64), RET #x;
      ⌜∀ n, float64Trunc v = some n → -2 ^ 63 ≤ n → n < 2 ^ 63 → x = W64 n⌝ }} := by
  iintro %Φ _ HΦ
  by_cases hc : ∃ n, float64Trunc v = some n ∧ -2 ^ 63 ≤ n ∧ n < 2 ^ 63
  · obtain ⟨n, hn, hlo, hhi⟩ := hc
    rw [float64_to_integer_expr_of_fits hn (by rw [go.integerBounds_int64]; exact hlo)
      (by rw [go.integerBounds_int64]; simp only; omega)]
    wp_auto
    iapply HΦ
    ipureintro
    intro n' hn' _ _
    rw [hn] at hn'
    cases hn'
    rfl
  · have hfalse : (float64Trunc v).any
        (fun n => (go.integerBounds go.int64).1 ≤ n ∧ n ≤ (go.integerBounds go.int64).2) = false := by
      rw [go.integerBounds_int64]
      cases h : float64Trunc v with
      | none => rfl
      | some n =>
        simp only [Option.any_some, decide_eq_false_iff_not]
        intro ⟨h1, h2⟩
        exact hc ⟨n, h, h1, by omega⟩
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    wp_apply wp_ArbitraryInt as %x _
    iapply HΦ
    ipureintro
    intro n hn hlo hhi
    exact absurd ⟨n, hn, hlo, hhi⟩ hc

/-- **`int(x)` of a `float64`**, the expression `wp_auto` leaves after the conversion's step (as
`wp_float64_to_int64`): some `int`, which is the truncation `n` of `x` whenever `n` fits. -/
theorem wp_float64_to_int (v : w64) :
    {{ (True : IProp GF) }}
      (if (float64Trunc v).any
          (fun n => (go.integerBounds go.int).1 ≤ n ∧ n ≤ (go.integerBounds go.int).2) then
        App (Val (GoInstruction (Convert go.untypedInt go.int))) #((float64Trunc v).getD 0)
      else App (Val (GoInstruction (Convert go.uint64 go.int))) ArbitraryInt : Expr) @ s; E
    {{ (x : w64), RET #x;
      ⌜∀ n, float64Trunc v = some n → -2 ^ 63 ≤ n → n < 2 ^ 63 → x = W64 n⌝ }} := by
  iintro %Φ _ HΦ
  by_cases hc : ∃ n, float64Trunc v = some n ∧ -2 ^ 63 ≤ n ∧ n < 2 ^ 63
  · obtain ⟨n, hn, hlo, hhi⟩ := hc
    rw [float64_to_integer_expr_of_fits hn (by rw [go.integerBounds_int]; exact hlo)
      (by rw [go.integerBounds_int]; simp only; omega)]
    wp_auto
    iapply HΦ
    ipureintro
    intro n' hn' _ _
    rw [hn] at hn'
    cases hn'
    rfl
  · have hfalse : (float64Trunc v).any
        (fun n => (go.integerBounds go.int).1 ≤ n ∧ n ≤ (go.integerBounds go.int).2) = false := by
      rw [go.integerBounds_int]
      cases h : float64Trunc v with
      | none => rfl
      | some n =>
        simp only [Option.any_some, decide_eq_false_iff_not]
        intro ⟨h1, h2⟩
        exact hc ⟨n, h, h1, by omega⟩
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    wp_apply wp_ArbitraryInt as %x _
    iapply HΦ
    ipureintro
    intro n hn hlo hhi
    exact absurd ⟨n, hn, hlo, hhi⟩ hc

/-- **`uint64(x)` of a `float64`**, the expression `wp_auto` leaves after the conversion's step (as
`wp_float64_to_int64`): some `uint64`, which is the truncation `n` of `x` whenever `n` fits. -/
theorem wp_float64_to_uint64 (v : w64) :
    {{ (True : IProp GF) }}
      (if (float64Trunc v).any
          (fun n => (go.integerBounds go.uint64).1 ≤ n ∧ n ≤ (go.integerBounds go.uint64).2) then
        App (Val (GoInstruction (Convert go.untypedInt go.uint64))) #((float64Trunc v).getD 0)
      else App (Val (GoInstruction (Convert go.uint64 go.uint64))) ArbitraryInt : Expr) @ s; E
    {{ (x : w64), RET #x;
      ⌜∀ n, float64Trunc v = some n → 0 ≤ n → n < 2 ^ 64 → x = W64 n⌝ }} := by
  iintro %Φ _ HΦ
  by_cases hc : ∃ n, float64Trunc v = some n ∧ 0 ≤ n ∧ n < 2 ^ 64
  · obtain ⟨n, hn, hlo, hhi⟩ := hc
    rw [float64_to_integer_expr_of_fits hn (by rw [go.integerBounds_uint64]; exact hlo)
      (by rw [go.integerBounds_uint64]; simp only; omega)]
    wp_auto
    iapply HΦ
    ipureintro
    intro n' hn' _ _
    rw [hn] at hn'
    cases hn'
    rfl
  · have hfalse : (float64Trunc v).any
        (fun n => (go.integerBounds go.uint64).1 ≤ n ∧ n ≤ (go.integerBounds go.uint64).2) =
          false := by
      rw [go.integerBounds_uint64]
      cases h : float64Trunc v with
      | none => rfl
      | some n =>
        simp only [Option.any_some, decide_eq_false_iff_not]
        intro ⟨h1, h2⟩
        exact hc ⟨n, h, h1, by omega⟩
    rw [hfalse]
    simp only [Bool.false_eq_true, ite_false]
    wp_apply wp_ArbitraryInt as %x _
    iapply HΦ
    ipureintro
    intro n hn hlo hhi
    exact absurd ⟨n, hn, hlo, hhi⟩ hc

end wp

namespace ieee754
open binary64

/-- The truncation of `Ceil`'s result (`decode y = (decode x).ceil`) for a finite `x` of value `q`
is `⌈q⌉`. -/
theorem float64Trunc_ceil {x y : w64} {s : Bool} {m : Rat} (hx : binary64.decode x = .finite s m)
    (hy : binary64.decode y = (binary64.decode x).ceil) :
    float64Trunc y = some (signed s m).ceil := by
  rw [hx] at hy
  simp only [FloatValue.ceil] at hy
  rw [float64Trunc_of_decode hy]
  cases s
  · simp [signed, Rat.floor_intCast]
  · simp only [ite_true, Rat.floor_intCast, signed]
    rw [Rat.ceil_eq_neg_floor_neg, Rat.neg_neg]

/-- **`int64(math.Ceil(d.Seconds()))`, as integers.** For `0 ≤ d < 2 ^ 63` (nanoseconds) and a
`float64` `f` of value `q` between `sec = d / 10⁹` and `sec + 1`, and exactly `sec` when `d` is a
whole number of seconds (`time.Duration.Seconds`'s spec), the truncation `k` of `Ceil(f)`
(`decode y = (decode f).ceil`) is between `sec` and `⌈d / 10⁹⌉`, and fits `int64`
(so `int64(y)` is `W64 k`, `wp_float64_to_int64`). -/
theorem float64Trunc_ceil_seconds {d : Int} {f y : w64} {s : Bool} {m : Rat}
    (hd : 0 ≤ d) (hdmax : d < 2 ^ 63) (hf : binary64.decode f = .finite s m)
    (h1 : ((d.tdiv 1000000000 : Int) : Rat) ≤ signed s m)
    (h2 : signed s m ≤ ((d.tdiv 1000000000 : Int) : Rat) + 1)
    (h3 : d.tmod 1000000000 = 0 → signed s m = ((d.tdiv 1000000000 : Int) : Rat))
    (hy : binary64.decode y = (binary64.decode f).ceil) :
    ∃ k, float64Trunc y = some k ∧ d.tdiv 1000000000 ≤ k ∧ k ≤ (d + 999999999) / 1000000000 ∧
      -2 ^ 63 ≤ k ∧ k < 2 ^ 63 := by
  refine ⟨_, float64Trunc_ceil hf hy, ?_⟩
  have hc1 : d.tdiv 1000000000 ≤ (signed s m).ceil := by
    have : (((d.tdiv 1000000000 : Int)) : Rat) ≤ (((signed s m).ceil : Int) : Rat) :=
      Rat.le_trans h1 Rat.le_ceil
    exact Rat.intCast_le_intCast.mp this
  have hc2 : (signed s m).ceil ≤ d.tdiv 1000000000 + 1 := by
    rw [Rat.ceil_le_iff, Rat.intCast_add, Rat.intCast_one]; exact h2
  have hdiv : d.tdiv 1000000000 = d / 1000000000 := Int.tdiv_eq_ediv_of_nonneg hd
  have hmod : d.tmod 1000000000 = d % 1000000000 := Int.tmod_eq_emod_of_nonneg hd
  refine ⟨hc1, ?_, by omega, by omega⟩
  by_cases hr : d % 1000000000 = 0
  · have hq := h3 (by rw [hmod]; exact hr)
    rw [hq, Rat.ceil_intCast]
    omega
  · omega

/-- **`int64(math.Ceil(d.Seconds()))` is `⌈d / 10⁹⌉` for `0 ≤ d < 2 ^ 53`.** With
`time.Duration.Seconds`'s spec (`f` of value between `sec = d / 10⁹` and `sec + 1`, exactly `sec`
when `d` is a whole number of seconds, and strictly above `sec` otherwise, as it is below
`2 ^ 53`), the truncation of `Ceil(f)` (`decode y = (decode f).ceil`) is the ceiling
`(d + 999999999) / 10⁹` (so `int64(y)` is `W64` of it, `wp_float64_to_int64`). -/
theorem float64Trunc_ceil_seconds_exact {d : Int} {f y : w64} {s : Bool} {m : Rat}
    (hd : 0 ≤ d) (hf : binary64.decode f = .finite s m)
    (h2 : signed s m ≤ ((d.tdiv 1000000000 : Int) : Rat) + 1)
    (h3 : d.tmod 1000000000 = 0 → signed s m = ((d.tdiv 1000000000 : Int) : Rat))
    (h4 : d.tmod 1000000000 ≠ 0 → ((d.tdiv 1000000000 : Int) : Rat) < signed s m)
    (hy : binary64.decode y = (binary64.decode f).ceil) :
    float64Trunc y = some ((d + 999999999) / 1000000000) := by
  rw [float64Trunc_ceil hf hy]
  congr 1
  have hdiv : d.tdiv 1000000000 = d / 1000000000 := Int.tdiv_eq_ediv_of_nonneg hd
  have hmod : d.tmod 1000000000 = d % 1000000000 := Int.tmod_eq_emod_of_nonneg hd
  by_cases hr : d % 1000000000 = 0
  · rw [h3 (by rw [hmod]; exact hr), Rat.ceil_intCast]
    omega
  · have hlt := h4 (by rw [hmod]; exact hr)
    have hc1 : d.tdiv 1000000000 < (signed s m).ceil := by
      have : (((d.tdiv 1000000000 : Int)) : Rat) < (((signed s m).ceil : Int) : Rat) :=
        rlt_le hlt Rat.le_ceil
      exact Rat.intCast_lt_intCast.mp this
    have hc2 : (signed s m).ceil ≤ d.tdiv 1000000000 + 1 := by
      rw [Rat.ceil_le_iff, Rat.intCast_add, Rat.intCast_one]; exact h2
    omega

end ieee754

end Perennial
