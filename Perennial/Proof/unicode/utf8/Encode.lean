/-
What `go.runeString` (the UTF-8 encoding of a rune) is, byte by byte, in the form `utf8.AppendRune` computes it.
-/
module

public import Perennial.Proof.unicode.utf8.DecodeLast

@[expose] public section

noncomputable section

namespace Perennial

namespace unicode.utf8

/-- The bytes `AppendRune` writes for a rune of value `n` as a `uint32`: `U+FFFD`'s for a surrogate half or a value above
`0x10FFFF` (a negative rune is one). -/
def encodeNat (n : Nat) : List w8 :=
  if n ≤ 127 then [BitVec.ofNat 8 n]
  else if n ≤ 2047 then [BitVec.ofNat 8 (192 + n / 64), BitVec.ofNat 8 (128 + n % 64)]
  else if n < 0xD800 ∨ 0xDFFF < n ∧ n ≤ 0xFFFF then
    [BitVec.ofNat 8 (224 + n / 4096), BitVec.ofNat 8 (128 + n / 64 % 64), BitVec.ofNat 8 (128 + n % 64)]
  else if 0xFFFF < n ∧ n ≤ 0x10FFFF then
    [BitVec.ofNat 8 (240 + n / 262144), BitVec.ofNat 8 (128 + n / 4096 % 64), BitVec.ofNat 8 (128 + n / 64 % 64),
      BitVec.ofNat 8 (128 + n % 64)]
  else [W8 0xEF, W8 0xBF, W8 0xBD]

theorem utf8EncodeChar_nat (c : Char) :
    (String.utf8EncodeChar c).map (fun b => BitVec.ofNat 8 b.toNat) = encodeNat c.val.toNat := by
  have hv : c.val.toNat < 0xD800 ∨ 0xDFFF < c.val.toNat ∧ c.val.toNat < 0x110000 := c.valid
  generalize hn : c.val.toNat = n at hv
  have fin : ∀ a b : Nat, a % 256 = b % 256 → BitVec.ofNat 8 (UInt8.ofNat a).toNat = BitVec.ofNat 8 b := by
    intro a b h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, UInt8.toNat_ofNat']
    omega
  by_cases h1 : n ≤ 127
  · have e : encodeNat n = [BitVec.ofNat 8 n] := by unfold encodeNat; rw [ite_eq_left h1]
    rw [e]; unfold String.utf8EncodeChar
    simp only [hn, h1, ↓reduceIte, List.map_cons, List.map_nil]
    rw [fin _ n (by omega)]
  by_cases h2 : n ≤ 2047
  · have e : encodeNat n = [BitVec.ofNat 8 (192 + n / 64), BitVec.ofNat 8 (128 + n % 64)] := by
      unfold encodeNat; rw [ite_eq_right h1, ite_eq_left h2]
    rw [e]; unfold String.utf8EncodeChar
    simp only [hn, h1, h2, ↓reduceIte, List.map_cons, List.map_nil]
    rw [fin _ (192 + n / 64) (by omega), fin _ (128 + n % 64) (by omega)]
  by_cases h3 : n ≤ 0xFFFF
  · have e : encodeNat n =
        [BitVec.ofNat 8 (224 + n / 4096), BitVec.ofNat 8 (128 + n / 64 % 64), BitVec.ofNat 8 (128 + n % 64)] := by
      unfold encodeNat; rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega)]
    rw [e]; unfold String.utf8EncodeChar
    simp only [hn, h1, h2, h3, ↓reduceIte, List.map_cons, List.map_nil]
    rw [fin _ (224 + n / 4096) (by omega), fin _ (128 + n / 64 % 64) (by omega), fin _ (128 + n % 64) (by omega)]
  · have e : encodeNat n = [BitVec.ofNat 8 (240 + n / 262144), BitVec.ofNat 8 (128 + n / 4096 % 64),
        BitVec.ofNat 8 (128 + n / 64 % 64), BitVec.ofNat 8 (128 + n % 64)] := by
      unfold encodeNat
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [e]; unfold String.utf8EncodeChar
    simp only [hn, h1, h2, h3, ↓reduceIte, List.map_cons, List.map_nil]
    rw [fin _ (240 + n / 262144) (by omega), fin _ (128 + n / 4096 % 64) (by omega),
      fin _ (128 + n / 64 % 64) (by omega), fin _ (128 + n % 64) (by omega)]

/-- The encoding of a rune, by its value as a `uint32`. -/
theorem runeString_eq (r : w32) : go.runeString (sint.Z r) = encodeNat r.toNat := by
  unfold go.runeString
  rw [utf8EncodeChar_nat]
  by_cases h : 0 ≤ sint.Z r ∧ (sint.Z r).toNat.isValidChar
  · have hr : (sint.Z r).toNat = r.toNat := by have := h.1; word
    rw [ite_eq_left h, Char.ofNat, dite_eq_left h.2]
    exact congrArg encodeNat hr
  · rw [ite_eq_right h]
    have hbad : ¬ (r.toNat < 0xD800 ∨ 0xDFFF < r.toNat ∧ r.toNat < 0x110000) := by
      intro hv
      have h0 : 0 ≤ sint.Z r := by word
      have hr : (sint.Z r).toNat = r.toNat := by word
      exact h ⟨h0, by rw [hr]; exact hv⟩
    have e : encodeNat r.toNat = [W8 0xEF, W8 0xBF, W8 0xBD] := by
      unfold encodeNat
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e]
    decide +kernel

/-! The bytes as `AppendRune` computes them. -/

theorem toNat_or_and63 (x : w8) : (W8 128 ||| x &&& W8 63).toNat = 128 + x.toNat % 64 := by
  rw [BitVec.toNat_or, toNat_and_63, show (W8 128).toNat = 2 ^ 6 * 2 by decide,
    ← Nat.two_pow_add_eq_or_of_lt (by omega)]

theorem toNat_or_192 (x : w8) (h : x.toNat < 32) : (W8 192 ||| x).toNat = 192 + x.toNat := by
  rw [BitVec.toNat_or, show (W8 192).toNat = 2 ^ 5 * 6 by decide, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

theorem toNat_or_224 (x : w8) (h : x.toNat < 16) : (W8 224 ||| x).toNat = 224 + x.toNat := by
  rw [BitVec.toNat_or, show (W8 224).toNat = 2 ^ 4 * 14 by decide, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

theorem toNat_or_240 (x : w8) (h : x.toNat < 8) : (W8 240 ||| x).toNat = 240 + x.toNat := by
  rw [BitVec.toNat_or, show (W8 240).toNat = 2 ^ 3 * 30 by decide, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- An arithmetic shift of a nonnegative rune. -/
theorem toNat_sshr (r : w32) (k : w64) (h : r.toNat < 2 ^ 31) :
    (r.sshiftRight' k).toNat = r.toNat / 2 ^ k.toNat := by
  have hm : r.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  rw [BitVec.sshiftRight', BitVec.sshiftRight_eq_of_msb_false hm, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `byte(x)` of a rune. -/
private theorem toNat_byte (x : w32) : (W8 (sint.Z x)).toNat = x.toNat % 256 := by word

private theorem byte_eq {b : w8} {n : Nat} (h : b.toNat = n) : b = BitVec.ofNat 8 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; have := b.isLt; omega)

private theorem sshr (r : w32) (k : w64) (m : Nat) (hr : r.toNat < 2 ^ 31) (hk : 2 ^ k.toNat = m) :
    (W8 (sint.Z (r.sshiftRight' k))).toNat = r.toNat / m % 256 := by
  rw [toNat_byte, toNat_sshr r k hr, hk]

/-- The two bytes `appendRuneNonASCII` computes. -/
theorem encodeNat_2 (r : w32) (h1 : 127 < r.toNat) (h2 : r.toNat ≤ 2047) :
    encodeNat r.toNat = [W8 192 ||| W8 (sint.Z (r.sshiftRight' (W64 6))), W8 128 ||| W8 (sint.Z r) &&& W8 63] := by
  have a := sshr r (W64 6) 64 (by omega) (by decide)
  have b := toNat_byte r
  unfold encodeNat
  rw [ite_eq_right (by omega), ite_eq_left h2]
  simp only [List.cons.injEq, _root_.and_true]
  refine ⟨(byte_eq ?_).symm, (byte_eq ?_).symm⟩
  · rw [toNat_or_192 _ (by omega)]; omega
  · rw [toNat_or_and63]; omega

/-- The three bytes `appendRuneNonASCII` computes. -/
theorem encodeNat_3 (r : w32) (h1 : 2047 < r.toNat) (h2 : r.toNat < 0xD800 ∨ 0xDFFF < r.toNat) (h3 : r.toNat ≤ 0xFFFF) :
    encodeNat r.toNat = [W8 224 ||| W8 (sint.Z (r.sshiftRight' (W64 12))),
      W8 128 ||| W8 (sint.Z (r.sshiftRight' (W64 6))) &&& W8 63, W8 128 ||| W8 (sint.Z r) &&& W8 63] := by
  have a := sshr r (W64 12) 4096 (by omega) (by decide)
  have a' := sshr r (W64 6) 64 (by omega) (by decide)
  have b := toNat_byte r
  unfold encodeNat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [List.cons.injEq, _root_.and_true]
  refine ⟨(byte_eq ?_).symm, (byte_eq ?_).symm, (byte_eq ?_).symm⟩
  · rw [toNat_or_224 _ (by omega)]; omega
  · rw [toNat_or_and63]; omega
  · rw [toNat_or_and63]; omega

/-- The four bytes `appendRuneNonASCII` computes. -/
theorem encodeNat_4 (r : w32) (h1 : 0xFFFF < r.toNat) (h2 : r.toNat ≤ 0x10FFFF) :
    encodeNat r.toNat = [W8 240 ||| W8 (sint.Z (r.sshiftRight' (W64 18))),
      W8 128 ||| W8 (sint.Z (r.sshiftRight' (W64 12))) &&& W8 63, W8 128 ||| W8 (sint.Z (r.sshiftRight' (W64 6))) &&& W8 63,
      W8 128 ||| W8 (sint.Z r) &&& W8 63] := by
  have a := sshr r (W64 18) 262144 (by omega) (by decide)
  have a' := sshr r (W64 12) 4096 (by omega) (by decide)
  have a'' := sshr r (W64 6) 64 (by omega) (by decide)
  have b := toNat_byte r
  unfold encodeNat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  simp only [List.cons.injEq, _root_.and_true]
  refine ⟨(byte_eq ?_).symm, (byte_eq ?_).symm, (byte_eq ?_).symm, (byte_eq ?_).symm⟩
  · rw [toNat_or_240 _ (by omega)]; omega
  · rw [toNat_or_and63]; omega
  · rw [toNat_or_and63]; omega
  · rw [toNat_or_and63]; omega

/-- `U+FFFD`'s bytes, for a value that is not a code point. -/
theorem encodeNat_bad (n : Nat) (h : (0xD800 ≤ n ∧ n ≤ 0xDFFF) ∨ 0x10FFFF < n) :
    encodeNat n = [W8 239, W8 191, W8 189] := by
  unfold encodeNat
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-! Decoding, then encoding. -/

private theorem lo3_hi3 {a b : Nat} (h1 : lo3 a ≤ b) (h2 : b ≤ hi3 a) :
    128 ≤ b ∧ b ≤ 191 ∧ (a = 224 → 160 ≤ b) ∧ (a = 237 → b ≤ 159) := by
  unfold lo3 at h1; unfold hi3 at h2
  split at h1 <;> split at h2 <;> omega

private theorem lo4_hi4 {a b : Nat} (h1 : lo4 a ≤ b) (h2 : b ≤ hi4 a) :
    128 ≤ b ∧ b ≤ 191 ∧ (a = 240 → 144 ≤ b) ∧ (a = 244 → b ≤ 143) := by
  unfold lo4 at h1; unfold hi4 at h2
  split at h1 <;> split at h2 <;> omega

/-- **The encoding of a decoded rune is the bytes it was decoded from**, unless they are an invalid sequence (`U+FFFD`
of width 1). -/
theorem runeString_decodeRune (s : GoString) (k : Nat) (hk : k < s.length)
    (h : ¬ ((go.decodeRune s k).1 = go.runeError ∧ (go.decodeRune s k).2 = k + 1)) :
    go.runeString (sint.Z (go.decodeRune s k).1) = (s.drop k).take ((go.decodeRune s k).2 - k) := by
  rw [go.decodeRune_drop] at h ⊢
  rw [List.drop_eq_getElem_cons hk] at h ⊢
  generalize s[k] = b0 at h ⊢
  generalize s.drop (k + 1) = t at h ⊢
  simp only [Nat.add_sub_cancel_left] at h ⊢
  have h' : ¬ ((go.decodeRune (b0 :: t) 0).1 = go.runeError ∧ (go.decodeRune (b0 :: t) 0).2 = 1) :=
    fun hh => h ⟨hh.1, by rw [hh.2]⟩
  clear h
  rw [runeString_eq]
  by_cases h0 : b0.toNat < 128
  · rw [decodeRune_ascii b0 t h0]
    simp only [List.take_succ_cons, List.take_zero, toNat_w32_of_w8]
    unfold encodeNat
    rw [ite_eq_left (by omega)]
    simp
  rw [decodeRune_multi b0 t (by omega)] at h' ⊢
  by_cases hi : (128 ≤ b0.toNat ∧ b0.toNat < 194) ∨ 245 ≤ b0.toNat
  · rw [decodeMulti_inv b0 t hi] at h'; exact absurd ⟨rfl, rfl⟩ h'
  by_cases h2 : b0.toNat ≤ 223
  · match t with
    | [] => rw [decodeMulti_2_nil b0 (by omega)] at h'; exact absurd ⟨rfl, rfl⟩ h'
    | b1 :: t =>
      rw [decodeMulti_2 b0 b1 t (by omega)] at h' ⊢
      split at h'
      · rename_i hb
        rw [ite_eq_left hb]
        have hr : (rune2 b0 b1).toNat = _ := val2 b0 b1
        simp only [List.take_succ_cons, List.take_zero]
        unfold encodeNat
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [List.cons.injEq, _root_.and_true]
        refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega
      · exact absurd ⟨rfl, rfl⟩ h'
  by_cases h3 : b0.toNat ≤ 239
  · match t with
    | [] => rw [decodeMulti_3_short b0 [] (by omega) (by simp)] at h'; exact absurd ⟨rfl, rfl⟩ h'
    | [b1] => rw [decodeMulti_3_short b0 [b1] (by omega) (by simp)] at h'; exact absurd ⟨rfl, rfl⟩ h'
    | b1 :: b2 :: t =>
      rw [decodeMulti_3 b0 b1 b2 t (by omega)] at h' ⊢
      split at h'
      · rename_i hb
        rw [ite_eq_left hb]
        have hr : (rune3 b0 b1 b2).toNat = _ := val3 b0 b1 b2
        have hb1 := lo3_hi3 hb.1 hb.2.1
        simp only [List.take_succ_cons, List.take_zero]
        unfold encodeNat
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [List.cons.injEq, _root_.and_true]
        refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega
      · exact absurd ⟨rfl, rfl⟩ h'
  · match t with
    | [] => rw [decodeMulti_4_short b0 [] (by omega) (by simp)] at h'; exact absurd ⟨rfl, rfl⟩ h'
    | [b1] => rw [decodeMulti_4_short b0 [b1] (by omega) (by simp)] at h'; exact absurd ⟨rfl, rfl⟩ h'
    | [b1, b2] => rw [decodeMulti_4_short b0 [b1, b2] (by omega) (by simp)] at h'; exact absurd ⟨rfl, rfl⟩ h'
    | b1 :: b2 :: b3 :: t =>
      rw [decodeMulti_4 b0 b1 b2 b3 t (by omega)] at h' ⊢
      split at h'
      · rename_i hb
        rw [ite_eq_left hb]
        have hr : (rune4 b0 b1 b2 b3).toNat = _ := val4 b0 b1 b2 b3
        have hb1 := lo4_hi4 hb.1 hb.2.1
        simp only [List.take_succ_cons, List.take_zero]
        unfold encodeNat
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        simp only [List.cons.injEq, _root_.and_true]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> rw [BitVec.toNat_ofNat] <;> omega
      · exact absurd ⟨rfl, rfl⟩ h'

/-- The encoding of an ASCII rune. -/
theorem runeString_ascii (r : w32) (h0 : 0 ≤ sint.Z r) (h : sint.Z r < 128) :
    go.runeString (sint.Z r) = [W8 (sint.Z r)] := by
  rw [runeString_eq]
  unfold encodeNat
  rw [ite_eq_left (by word)]
  simp only [List.cons.injEq, _root_.and_true]
  word

/-- An encoding is not empty. -/
theorem runeString_ne_nil (r : w32) : go.runeString (sint.Z r) ≠ [] := by
  rw [runeString_eq]
  unfold encodeNat
  repeat' split
  all_goals simp

/-- A decoded rune is a code point that UTF-8 can encode. -/
theorem decodeRune_valid (s : GoString) (k : Nat) (hk : k < s.length) :
    0 ≤ sint.Z (go.decodeRune s k).1 ∧ sint.Z (go.decodeRune s k).1 < 0xD800 ∨
      0xDFFF < sint.Z (go.decodeRune s k).1 ∧ sint.Z (go.decodeRune s k).1 ≤ 0x10FFFF := by
  have hE := go.runeError_sint
  rw [go.decodeRune_drop, List.drop_eq_getElem_cons hk]
  generalize s[k] = b0
  generalize s.drop (k + 1) = t
  simp only
  by_cases h0 : b0.toNat < 128
  · rw [decodeRune_ascii b0 t h0]; left; constructor <;> word
  rw [decodeRune_multi b0 t (by omega)]
  by_cases hi : (128 ≤ b0.toNat ∧ b0.toNat < 194) ∨ 245 ≤ b0.toNat
  · rw [decodeMulti_inv b0 t hi]; simp only; omega
  by_cases h2 : b0.toNat ≤ 223
  · match t with
    | [] => rw [decodeMulti_2_nil b0 (by omega)]; simp only; omega
    | b1 :: t =>
      rw [decodeMulti_2 b0 b1 t (by omega)]
      split
      · have hr : (rune2 b0 b1).toNat = _ := val2 b0 b1
        have := sint_of_toNat (rune2 b0 b1) (by omega)
        simp only; omega
      · simp only; omega
  by_cases h3 : b0.toNat ≤ 239
  · match t with
    | [] => rw [decodeMulti_3_short b0 [] (by omega) (by simp)]; simp only; omega
    | [b1] => rw [decodeMulti_3_short b0 [b1] (by omega) (by simp)]; simp only; omega
    | b1 :: b2 :: t =>
      rw [decodeMulti_3 b0 b1 b2 t (by omega)]
      split
      · rename_i hb
        have hb1 := lo3_hi3 hb.1 hb.2.1
        have hr : (rune3 b0 b1 b2).toNat = _ := val3 b0 b1 b2
        have := sint_of_toNat (rune3 b0 b1 b2) (by omega)
        simp only; omega
      · simp only; omega
  · match t with
    | [] => rw [decodeMulti_4_short b0 [] (by omega) (by simp)]; simp only; omega
    | [b1] => rw [decodeMulti_4_short b0 [b1] (by omega) (by simp)]; simp only; omega
    | [b1, b2] => rw [decodeMulti_4_short b0 [b1, b2] (by omega) (by simp)]; simp only; omega
    | b1 :: b2 :: b3 :: t =>
      rw [decodeMulti_4 b0 b1 b2 b3 t (by omega)]
      split
      · rename_i hb
        have hb1 := lo4_hi4 hb.1 hb.2.1
        have hr : (rune4 b0 b1 b2 b3).toNat = _ := val4 b0 b1 b2 b3
        have := sint_of_toNat (rune4 b0 b1 b2 b3) (by omega)
        simp only; omega
      · simp only; omega

end unicode.utf8

end Perennial
