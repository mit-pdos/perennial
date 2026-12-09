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
  decodes to it exactly (`decode_ratToFloat64_int`, `decode_int64ToFloat64`).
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

end ieee754

end Perennial
