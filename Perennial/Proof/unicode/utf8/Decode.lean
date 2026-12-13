/-
`DecodeRuneInString`'s decoding is a range loop's (`go.decodeRune`): what `decodeRuneInStringSlow`'s
proof needs about the tables `first` and `acceptRanges`, and about `go.decodeMulti`, by the class of
the first byte.
-/
module

public import Perennial.Proof.unicode.utf8.Base
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section

-- (the decodeMulti lemmas share one simp set across the sequence lengths)
set_option linter.unusedSimpArgs false

namespace Perennial

namespace unicode.utf8

/-! The first byte's entry of `first`, by the byte's class. -/

/-- The classes of first bytes: ASCII and invalid (`as`, `xx`), and each kind of sequence head. -/
def firstClassOk (n : Nat) (x : Nat) : Prop :=
  (240 ≤ x → (x = 240 ∧ n < 128) ∨ (x = 241 ∧ ((128 ≤ n ∧ n < 194) ∨ 245 ≤ n))) ∧
  (x < 240 → (x = 2 ∧ 194 ≤ n ∧ n ≤ 223) ∨ (x = 19 ∧ n = 224) ∨
    (x = 3 ∧ ((225 ≤ n ∧ n ≤ 236) ∨ (238 ≤ n ∧ n ≤ 239))) ∨ (x = 35 ∧ n = 237) ∨
    (x = 52 ∧ n = 240) ∨ (x = 4 ∧ 241 ≤ n ∧ n ≤ 243) ∨ (x = 68 ∧ n = 244))

instance (n x : Nat) : Decidable (firstClassOk n x) := by unfold firstClassOk; infer_instance

theorem firstVal_class_all :
    ((List.range 256).all fun n => decide (firstClassOk n (firstVal.arr.getD n (W8 0)).toNat)) = true := by
  decide +kernel

theorem firstVal_class (c : w8) :
    firstClassOk c.toNat (firstVal.arr.getD c.toNat (W8 0)).toNat :=
  of_decide_eq_true (List.all_eq_true.1 firstVal_class_all c.toNat (List.mem_range.2 c.isLt))

/-! Words. -/

theorem toNat_w32_of_w8 (b : w8) : (W32 (uint.Z b)).toNat = b.toNat := by word

theorem toNat_and_63 (b : w8) : (b &&& W8 63).toNat = b.toNat % 64 := by
  rw [BitVec.toNat_and, show (W8 63).toNat = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
theorem toNat_and_31 (b : w8) : (b &&& W8 31).toNat = b.toNat % 32 := by
  rw [BitVec.toNat_and, show (W8 31).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
theorem toNat_and_15 (b : w8) : (b &&& W8 15).toNat = b.toNat % 16 := by
  rw [BitVec.toNat_and, show (W8 15).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
theorem toNat_and_7 (b : w8) : (b &&& W8 7).toNat = b.toNat % 8 := by
  rw [BitVec.toNat_and, show (W8 7).toNat = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

theorem toNat_shl6 (a : w32) : (a <<< W64 6).toNat = a.toNat * 64 % 2 ^ 32 := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (W64 6).toNat = 6 from rfl]
theorem toNat_shl12 (a : w32) : (a <<< W64 12).toNat = a.toNat * 4096 % 2 ^ 32 := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (W64 12).toNat = 12 from rfl]
theorem toNat_shl18 (a : w32) : (a <<< W64 18).toNat = a.toNat * 262144 % 2 ^ 32 := by
  rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (W64 18).toNat = 18 from rfl]

theorem toNat_or_add (x y : w32) (k : Nat) (hy : y.toNat < 2 ^ k) (hx : x.toNat % 2 ^ k = 0) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_or]
  obtain ⟨m, hm⟩ : ∃ m, x.toNat = 2 ^ k * m :=
    ⟨x.toNat / 2 ^ k, by have := Nat.div_add_mod x.toNat (2 ^ k); omega⟩
  rw [hm, ← Nat.two_pow_add_eq_or_of_lt hy]

/-- The rune of a two-byte sequence. -/
theorem val2 (a b : w8) :
    (W32 (uint.Z (a &&& W8 31)) <<< W64 6 ||| W32 (uint.Z (b &&& W8 63))).toNat =
      a.toNat % 32 * 64 + b.toNat % 64 := by
  have ha := toNat_and_31 a
  have hb := toNat_and_63 b
  rw [toNat_or_add _ _ 6 (by rw [toNat_w32_of_w8, hb]; omega)
    (by rw [toNat_shl6, toNat_w32_of_w8, ha]; omega),
    toNat_shl6, toNat_w32_of_w8, toNat_w32_of_w8, ha, hb]
  omega

/-- The rune of a three-byte sequence. -/
theorem val3 (a b c : w8) :
    (W32 (uint.Z (a &&& W8 15)) <<< W64 12 ||| W32 (uint.Z (b &&& W8 63)) <<< W64 6 |||
      W32 (uint.Z (c &&& W8 63))).toNat =
      a.toNat % 16 * 4096 + b.toNat % 64 * 64 + c.toNat % 64 := by
  have ha := toNat_and_15 a
  have hb := toNat_and_63 b
  have hc := toNat_and_63 c
  have h1 : (W32 (uint.Z (a &&& W8 15)) <<< W64 12).toNat = a.toNat % 16 * 4096 := by
    rw [toNat_shl12, toNat_w32_of_w8, ha]; omega
  have h2 : (W32 (uint.Z (b &&& W8 63)) <<< W64 6).toNat = b.toNat % 64 * 64 := by
    rw [toNat_shl6, toNat_w32_of_w8, hb]; omega
  have h12 := toNat_or_add (W32 (uint.Z (a &&& W8 15)) <<< W64 12)
    (W32 (uint.Z (b &&& W8 63)) <<< W64 6) 12 (by rw [h2]; omega) (by rw [h1]; omega)
  rw [toNat_or_add _ _ 6 (by rw [toNat_w32_of_w8, hc]; omega) (by rw [h12, h1, h2]; omega),
    h12, h1, h2, toNat_w32_of_w8, hc]

/-- The rune of a four-byte sequence. -/
theorem val4 (a b c d : w8) :
    (W32 (uint.Z (a &&& W8 7)) <<< W64 18 ||| W32 (uint.Z (b &&& W8 63)) <<< W64 12 |||
      W32 (uint.Z (c &&& W8 63)) <<< W64 6 ||| W32 (uint.Z (d &&& W8 63))).toNat =
      a.toNat % 8 * 262144 + b.toNat % 64 * 4096 + c.toNat % 64 * 64 + d.toNat % 64 := by
  have ha := toNat_and_7 a
  have hb := toNat_and_63 b
  have hc := toNat_and_63 c
  have hd := toNat_and_63 d
  have h1 : (W32 (uint.Z (a &&& W8 7)) <<< W64 18).toNat = a.toNat % 8 * 262144 := by
    rw [toNat_shl18, toNat_w32_of_w8, ha]; omega
  have h2 : (W32 (uint.Z (b &&& W8 63)) <<< W64 12).toNat = b.toNat % 64 * 4096 := by
    rw [toNat_shl12, toNat_w32_of_w8, hb]; omega
  have h3 : (W32 (uint.Z (c &&& W8 63)) <<< W64 6).toNat = c.toNat % 64 * 64 := by
    rw [toNat_shl6, toNat_w32_of_w8, hc]; omega
  have h12 := toNat_or_add (W32 (uint.Z (a &&& W8 7)) <<< W64 18)
    (W32 (uint.Z (b &&& W8 63)) <<< W64 12) 18 (by rw [h2]; omega) (by rw [h1]; omega)
  have h123 := toNat_or_add (W32 (uint.Z (a &&& W8 7)) <<< W64 18 |||
    W32 (uint.Z (b &&& W8 63)) <<< W64 12) (W32 (uint.Z (c &&& W8 63)) <<< W64 6) 12
    (by rw [h3]; omega) (by rw [h12, h1, h2]; omega)
  rw [toNat_or_add _ _ 6 (by rw [toNat_w32_of_w8, hd]; omega) (by rw [h123, h12, h1, h2, h3]; omega),
    h123, h12, h1, h2, h3, toNat_w32_of_w8, hd]

theorem sint_of_toNat (r : w32) (h : r.toNat < 2 ^ 31) : sint.Z r = r.toNat := by word

/-! `go.decodeRune` by the class of the first byte. -/

set_option maxRecDepth 100000 in
theorem decodeRune_ascii (b0 : w8) (t : GoString) (h : b0.toNat < 128) :
    go.decodeRune (b0 :: t) 0 = (W32 (uint.Z b0), 1) := by
  have h' : uint.Z ((List.drop 0 (b0 :: t)).getD 0 0) < 0x80 := by
    rw [List.drop_zero, List.getD_cons_zero]; word
  unfold go.decodeRune
  rw [ite_eq_left h', List.drop_zero, List.getD_cons_zero]

set_option maxRecDepth 100000 in
theorem decodeRune_multi (b0 : w8) (t : GoString) (h : 128 ≤ b0.toNat) :
    go.decodeRune (b0 :: t) 0 = go.decodeMulti (b0 :: t) := by
  have h' : ¬ uint.Z ((List.drop 0 (b0 :: t)).getD 0 0) < 0x80 := by
    rw [List.drop_zero, List.getD_cons_zero]; word
  unfold go.decodeRune
  rw [ite_eq_right h', List.drop_zero, Nat.zero_add]

theorem uZ (b : w8) : uint.Z b = (b.toNat : Int) := by word

/-- The rune of a two-, three- or four-byte sequence. -/
abbrev rune2 (a b : w8) : w32 := W32 (uint.Z (a &&& W8 31)) <<< W64 6 ||| W32 (uint.Z (b &&& W8 63))
abbrev rune3 (a b c : w8) : w32 :=
  W32 (uint.Z (a &&& W8 15)) <<< W64 12 ||| W32 (uint.Z (b &&& W8 63)) <<< W64 6 |||
    W32 (uint.Z (c &&& W8 63))
abbrev rune4 (a b c d : w8) : w32 :=
  W32 (uint.Z (a &&& W8 7)) <<< W64 18 ||| W32 (uint.Z (b &&& W8 63)) <<< W64 12 |||
    W32 (uint.Z (c &&& W8 63)) <<< W64 6 ||| W32 (uint.Z (d &&& W8 63))

theorem decodeMulti_inv (b0 : w8) (t : GoString)
    (h0 : (128 ≤ b0.toNat ∧ b0.toNat < 194) ∨ 245 ≤ b0.toNat) :
    go.decodeMulti (b0 :: t) = (go.runeError, 1) := by
  have hv2 := val2 b0 (t.getD 0 0)
  have hv4 := val4 b0 (t.getD 0 0) (t.getD 1 0) (t.getD 2 0)
  have hs2 := sint_of_toNat (rune2 b0 (t.getD 0 0)) (by rw [hv2]; omega)
  have hs4 := sint_of_toNat (rune4 b0 (t.getD 0 0) (t.getD 1 0) (t.getD 2 0)) (by rw [hv4]; omega)
  unfold go.decodeMulti
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil, rune2, rune3, rune4] at *
  have := uZ b0; have := uZ (t.getD 0 0); have := uZ (t.getD 1 0); have := uZ (t.getD 2 0)
  repeat' split
  all_goals first | rfl | omega

theorem decodeMulti_2 (b0 b1 : w8) (t : GoString) (h0 : 194 ≤ b0.toNat ∧ b0.toNat ≤ 223) :
    go.decodeMulti (b0 :: b1 :: t) =
      if 128 ≤ b1.toNat ∧ b1.toNat ≤ 191 then (rune2 b0 b1, 2) else (go.runeError, 1) := by
  have hv2 := val2 b0 b1
  have hs2 := sint_of_toNat (rune2 b0 b1) (by rw [hv2]; omega)
  unfold go.decodeMulti
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil, rune2, rune3, rune4] at *
  have := uZ b0; have := uZ b1; have := uZ (t.getD 0 0); have := uZ (t.getD 1 0)
  repeat' split
  all_goals first | rfl | omega

theorem decodeMulti_2_nil (b0 : w8) (h0 : 194 ≤ b0.toNat ∧ b0.toNat ≤ 223) :
    go.decodeMulti [b0] = (go.runeError, 1) := by
  unfold go.decodeMulti
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil, rune2, rune3, rune4] at *
  have := uZ b0
  repeat' split
  all_goals first | rfl | omega

/-- The second byte's range of a three-byte sequence, by its first byte. -/
def lo3 (n0 : Nat) : Nat := if n0 = 224 then 160 else 128
def hi3 (n0 : Nat) : Nat := if n0 = 237 then 159 else 191
def lo4 (n0 : Nat) : Nat := if n0 = 240 then 144 else 128
def hi4 (n0 : Nat) : Nat := if n0 = 244 then 143 else 191

theorem decodeMulti_3 (b0 b1 b2 : w8) (t : GoString) (h0 : 224 ≤ b0.toNat ∧ b0.toNat ≤ 239) :
    go.decodeMulti (b0 :: b1 :: b2 :: t) =
      if lo3 b0.toNat ≤ b1.toNat ∧ b1.toNat ≤ hi3 b0.toNat ∧ 128 ≤ b2.toNat ∧ b2.toNat ≤ 191 then
        (rune3 b0 b1 b2, 3) else (go.runeError, 1) := by
  have hv3 := val3 b0 b1 b2
  have hs3 := sint_of_toNat (rune3 b0 b1 b2) (by rw [hv3]; omega)
  unfold go.decodeMulti
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, rune3, lo3, hi3] at *
  have := uZ b0; have := uZ b1; have := uZ b2; have := uZ (t.getD 0 0)
  repeat' split
  all_goals first | rfl | omega

theorem decodeMulti_3_short (b0 : w8) (t : GoString) (h0 : 224 ≤ b0.toNat ∧ b0.toNat ≤ 239)
    (ht : t.length < 2) : go.decodeMulti (b0 :: t) = (go.runeError, 1) := by
  unfold go.decodeMulti
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil, rune2, rune3, rune4] at *
  have := uZ b0; have := uZ (t.getD 0 0); have := uZ (t.getD 1 0); have := uZ (t.getD 2 0)
  repeat' split
  all_goals first | rfl | omega

theorem decodeMulti_4 (b0 b1 b2 b3 : w8) (t : GoString) (h0 : 240 ≤ b0.toNat ∧ b0.toNat ≤ 244) :
    go.decodeMulti (b0 :: b1 :: b2 :: b3 :: t) =
      if lo4 b0.toNat ≤ b1.toNat ∧ b1.toNat ≤ hi4 b0.toNat ∧ 128 ≤ b2.toNat ∧ b2.toNat ≤ 191 ∧
          128 ≤ b3.toNat ∧ b3.toNat ≤ 191 then
        (rune4 b0 b1 b2 b3, 4) else (go.runeError, 1) := by
  have hv4 := val4 b0 b1 b2 b3
  have hs4 := sint_of_toNat (rune4 b0 b1 b2 b3) (by rw [hv4]; omega)
  unfold go.decodeMulti
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, rune4, lo4, hi4] at *
  have := uZ b0; have := uZ b1; have := uZ b2; have := uZ b3
  repeat' split
  all_goals first | rfl | omega

theorem decodeMulti_4_short (b0 : w8) (t : GoString) (h0 : 240 ≤ b0.toNat ∧ b0.toNat ≤ 244)
    (ht : t.length < 3) : go.decodeMulti (b0 :: t) = (go.runeError, 1) := by
  unfold go.decodeMulti
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.length_cons, List.length_nil, rune2, rune3, rune4] at *
  have := uZ b0; have := uZ (t.getD 0 0); have := uZ (t.getD 1 0); have := uZ (t.getD 2 0)
  repeat' split
  all_goals first | rfl | omega

/-! The results of `decodeRuneInStringSlow`'s paths, by the class of the first byte `c` (its
entry `x` of `first`, the range `[lo, hi]` of its `acceptRanges` entry). -/

/-- The `acceptRanges` entry of `x >>> 4`, for the entries of `first` below `as`. -/
def acceptOk (x lo hi : Nat) : Prop :=
  (x / 16 = 0 → lo = 128 ∧ hi = 191) ∧ (x / 16 = 1 → lo = 160 ∧ hi = 191) ∧
  (x / 16 = 2 → lo = 128 ∧ hi = 159) ∧ (x / 16 = 3 → lo = 144 ∧ hi = 191) ∧
  (x / 16 = 4 → lo = 128 ∧ hi = 143)

/-- A first byte `x ≥ as` (ASCII or invalid): the masked result. -/
theorem slow_as (c x : w8) (rest : GoString) (hcls : firstClassOk c.toNat x.toNat)
    (hx : 240 ≤ x.toNat) :
    (W32 (uint.Z c) &&& ~~~(W32 (uint.Z x) <<< W64 31).sshiftRight' (W64 31) |||
        W32 65533 &&& (W32 (uint.Z x) <<< W64 31).sshiftRight' (W64 31)) =
      (go.decodeRune (c :: rest) 0).1 ∧ 1 = (go.decodeRune (c :: rest) 0).2 := by
  rcases hcls.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : x = W8 240 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
    rw [decodeRune_ascii c rest h2]
    have hm : (W32 (uint.Z (W8 240)) <<< W64 31).sshiftRight' (W64 31) = 0 := by decide
    rw [hm]
    exact ⟨by
      apply BitVec.eq_of_toNat_eq; simp
      rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod], rfl⟩
  · obtain rfl : x = W8 241 := BitVec.eq_of_toNat_eq (by rw [h1]; rfl)
    rw [decodeRune_multi c rest (by omega), decodeMulti_inv c rest h2]
    have hm : (W32 (uint.Z (W8 241)) <<< W64 31).sshiftRight' (W64 31) = BitVec.allOnes 32 := by decide
    rw [hm]
    exact ⟨by simp [go.runeError], rfl⟩

/-- Too short for the sequence its first byte starts. -/
theorem slow_short (c x : w8) (rest : GoString) (hcls : firstClassOk c.toNat x.toNat)
    (hx : x.toNat < 240) (hlen : rest.length + 1 < x.toNat % 8) :
    W32 65533 = (go.decodeRune (c :: rest) 0).1 ∧ 1 = (go.decodeRune (c :: rest) 0).2 := by
  have h := hcls.2 hx
  rw [decodeRune_multi c rest (by omega)]
  have : go.decodeMulti (c :: rest) = (go.runeError, 1) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨⟩ | ⟨_, _⟩ := rest
      · exact decodeMulti_2_nil c ⟨by omega, by omega⟩
      · simp at hlen; omega
    all_goals first
      | exact decodeMulti_3_short c rest ⟨by omega, by omega⟩ (by omega)
      | exact decodeMulti_4_short c rest ⟨by omega, by omega⟩ (by omega)
  rw [this]; exact ⟨rfl, rfl⟩

/-- A second byte outside the accepted range. -/
theorem slow_bad1 (c x c1 : w8) (rest : GoString) (lo hi : Nat) (hcls : firstClassOk c.toNat x.toNat)
    (hacc : acceptOk x.toNat lo hi) (hx : x.toNat < 240) (hlen : x.toNat % 8 ≤ rest.length + 2)
    (h1 : c1.toNat < lo ∨ hi < c1.toNat) :
    W32 65533 = (go.decodeRune (c :: c1 :: rest) 0).1 ∧ 1 = (go.decodeRune (c :: c1 :: rest) 0).2 := by
  have h := hcls.2 hx
  obtain ⟨n0, a1, a2, a3, a4⟩ := hacc
  rw [decodeRune_multi _ _ (by omega)]
  have : go.decodeMulti (c :: c1 :: rest) = (go.runeError, 1) := by
    rcases h with ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩
    · rw [decodeMulti_2 _ _ _ ⟨by omega, by omega⟩, ite_eq_right (by have := n0 (by omega); omega)]
    · obtain ⟨⟩ | ⟨c2, rest⟩ := rest
      · exact decodeMulti_3_short _ _ ⟨by omega, by omega⟩ (by simp)
      · rw [decodeMulti_3 _ _ _ _ ⟨by omega, by omega⟩, ite_eq_right (by
          have := a1 (by omega); simp only [lo3, hi3]; (repeat' split) <;> omega)]
    all_goals first
      | (obtain ⟨⟩ | ⟨c2, rest⟩ := rest
         · exact decodeMulti_3_short _ _ ⟨by omega, by omega⟩ (by simp)
         · rw [decodeMulti_3 _ _ _ _ ⟨by omega, by omega⟩, ite_eq_right (by
             first
               | (have := n0 (by omega); simp only [lo3, hi3]; (repeat' split) <;> omega)
               | (have := a2 (by omega); simp only [lo3, hi3]; (repeat' split) <;> omega))])
      | (obtain ⟨⟩ | ⟨c2, ⟨⟩ | ⟨c3, rest⟩⟩ := rest
         · exact decodeMulti_4_short _ _ ⟨by omega, by omega⟩ (by simp)
         · exact decodeMulti_4_short _ _ ⟨by omega, by omega⟩ (by simp)
         · rw [decodeMulti_4 _ _ _ _ _ ⟨by omega, by omega⟩, ite_eq_right (by
             first
               | (have := a3 (by omega); simp only [lo4, hi4]; (repeat' split) <;> omega)
               | (have := n0 (by omega); simp only [lo4, hi4]; (repeat' split) <;> omega)
               | (have := a4 (by omega); simp only [lo4, hi4]; (repeat' split) <;> omega))])
  rw [this]; exact ⟨rfl, rfl⟩

/-- A two-byte sequence. -/
theorem slow_ok2 (c x c1 : w8) (rest : GoString) (lo hi : Nat) (hcls : firstClassOk c.toNat x.toNat)
    (hacc : acceptOk x.toNat lo hi) (hx : x.toNat < 240) (hsz : x.toNat % 8 ≤ 2)
    (h1 : lo ≤ c1.toNat ∧ c1.toNat ≤ hi) :
    rune2 c c1 = (go.decodeRune (c :: c1 :: rest) 0).1 ∧ 2 = (go.decodeRune (c :: c1 :: rest) 0).2 := by
  have h := hcls.2 hx
  obtain ⟨n0, a1, a2, a3, a4⟩ := hacc
  rw [decodeRune_multi _ _ (by omega)]
  rcases h with ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩ | ⟨hx', h2⟩
  · rw [decodeMulti_2 _ _ _ ⟨by omega, by omega⟩, ite_eq_left (by have := n0 (by omega); omega)]
    exact ⟨rfl, rfl⟩
  all_goals omega

/-- A third byte that is not a continuation byte. -/
theorem slow_bad2 (c x c1 c2 : w8) (rest : GoString)
    (hcls : firstClassOk c.toNat x.toNat) (hx : x.toNat < 240) (hsz : ¬ x.toNat % 8 ≤ 2)
    (h2 : c2.toNat < 128 ∨ 191 < c2.toNat) :
    W32 65533 = (go.decodeRune (c :: c1 :: c2 :: rest) 0).1 ∧
      1 = (go.decodeRune (c :: c1 :: c2 :: rest) 0).2 := by
  have h := hcls.2 hx
  rw [decodeRune_multi _ _ (by omega)]
  have : go.decodeMulti (c :: c1 :: c2 :: rest) = (go.runeError, 1) := by
    rcases h with ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩
    · omega
    all_goals first
      | rw [decodeMulti_3 _ _ _ _ ⟨by omega, by omega⟩, ite_eq_right (by omega)]
      | (obtain ⟨⟩ | ⟨c3, rest⟩ := rest
         · exact decodeMulti_4_short _ _ ⟨by omega, by omega⟩ (by simp)
         · rw [decodeMulti_4 _ _ _ _ _ ⟨by omega, by omega⟩, ite_eq_right (by omega)])
  rw [this]; exact ⟨rfl, rfl⟩

/-- A three-byte sequence. -/
theorem slow_ok3 (c x c1 c2 : w8) (rest : GoString) (lo hi : Nat) (hcls : firstClassOk c.toNat x.toNat)
    (hacc : acceptOk x.toNat lo hi) (hx : x.toNat < 240) (hsz : ¬ x.toNat % 8 ≤ 2)
    (hsz3 : x.toNat % 8 ≤ 3) (h1 : lo ≤ c1.toNat ∧ c1.toNat ≤ hi)
    (h2 : 128 ≤ c2.toNat ∧ c2.toNat ≤ 191) :
    rune3 c c1 c2 = (go.decodeRune (c :: c1 :: c2 :: rest) 0).1 ∧
      3 = (go.decodeRune (c :: c1 :: c2 :: rest) 0).2 := by
  have h := hcls.2 hx
  obtain ⟨n0, a1, a2, a3, a4⟩ := hacc
  rw [decodeRune_multi _ _ (by omega)]
  rcases h with ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩ | ⟨hx', h3⟩
  all_goals first
    | omega
    | (rw [decodeMulti_3 _ _ _ _ ⟨by omega, by omega⟩, ite_eq_left (by
        first
          | (have := n0 (by omega); simp only [lo3, hi3]; (repeat' split) <;> omega)
          | (have := a1 (by omega); simp only [lo3, hi3]; (repeat' split) <;> omega)
          | (have := a2 (by omega); simp only [lo3, hi3]; (repeat' split) <;> omega))]
       exact ⟨rfl, rfl⟩)

/-- A fourth byte that is not a continuation byte. -/
theorem slow_bad3 (c x c1 c2 c3 : w8) (rest : GoString) (hcls : firstClassOk c.toNat x.toNat)
    (hx : x.toNat < 240) (hsz3 : ¬ x.toNat % 8 ≤ 3) (h3 : c3.toNat < 128 ∨ 191 < c3.toNat) :
    W32 65533 = (go.decodeRune (c :: c1 :: c2 :: c3 :: rest) 0).1 ∧
      1 = (go.decodeRune (c :: c1 :: c2 :: c3 :: rest) 0).2 := by
  have h := hcls.2 hx
  rw [decodeRune_multi _ _ (by omega)]
  have : go.decodeMulti (c :: c1 :: c2 :: c3 :: rest) = (go.runeError, 1) := by
    rcases h with ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩
    all_goals first
      | omega
      | rw [decodeMulti_4 _ _ _ _ _ ⟨by omega, by omega⟩, ite_eq_right (by omega)]
  rw [this]; exact ⟨rfl, rfl⟩

/-- A four-byte sequence. -/
theorem slow_ok4 (c x c1 c2 c3 : w8) (rest : GoString) (lo hi : Nat)
    (hcls : firstClassOk c.toNat x.toNat) (hacc : acceptOk x.toNat lo hi) (hx : x.toNat < 240)
    (hsz3 : ¬ x.toNat % 8 ≤ 3) (h1 : lo ≤ c1.toNat ∧ c1.toNat ≤ hi)
    (h2 : 128 ≤ c2.toNat ∧ c2.toNat ≤ 191) (h3 : 128 ≤ c3.toNat ∧ c3.toNat ≤ 191) :
    rune4 c c1 c2 c3 = (go.decodeRune (c :: c1 :: c2 :: c3 :: rest) 0).1 ∧
      4 = (go.decodeRune (c :: c1 :: c2 :: c3 :: rest) 0).2 := by
  have h := hcls.2 hx
  obtain ⟨n0, a1, a2, a3, a4⟩ := hacc
  rw [decodeRune_multi _ _ (by omega)]
  rcases h with ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩ | ⟨hx', h4⟩
  all_goals first
    | omega
    | (rw [decodeMulti_4 _ _ _ _ _ ⟨by omega, by omega⟩, ite_eq_left (by
        first
          | (have := a3 (by omega); simp only [lo4, hi4]; (repeat' split) <;> omega)
          | (have := n0 (by omega); simp only [lo4, hi4]; (repeat' split) <;> omega)
          | (have := a4 (by omega); simp only [lo4, hi4]; (repeat' split) <;> omega))]
       exact ⟨rfl, rfl⟩)

theorem firstVal_class_of (c x : w8) (i : Nat) (hi : i = c.toNat) (p : i < firstVal.arr.length)
    (h : firstVal.arr[i] = x) : firstClassOk c.toNat x.toNat := by
  subst hi
  have := firstVal_class c
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p, Option.getD_some, h] at this

theorem acceptVal_of [GooseExts] (x : w8) (ar : acceptRange) (i : Nat) (hi : i = x.toNat / 16)
    (p : i < acceptRangesVal.arr.length) (h : acceptRangesVal.arr[i] = ar) :
    acceptOk x.toNat ar.lo'.toNat ar.hi'.toNat := by
  subst h
  unfold acceptOk
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩ <;>
    (simp only [← hi] at h0; subst h0; exact ⟨rfl, rfl⟩)

theorem idx_shr4 (x : w8) : (sint.Z (W64 (uint.Z (x >>> W64 4)))).toNat = x.toNat / 16 := by
  have : (x >>> W64 4).toNat = x.toNat / 16 := by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (W64 4).toNat = 4 from rfl]
  word

theorem idx_byte (c : w8) : (sint.Z (W64 (uint.Z c))).toNat = c.toNat := by word

end unicode.utf8

end Perennial
