/-
Shared definitions of the proofs of the Go `fmt` package: its `isPkgInit`, `SprintfOut` (the
relation the result of `Sprintf` satisfies), the decimals and hexadecimals its integer directives
write, the well-formedness of arguments (`ArgsWf`), and lemmas about them.
-/
module

public import Perennial.Proof.sync.Base
public import Perennial.Proof.sync.PoolDefs
public import Perennial.Proof.io.Base
public import Perennial.Proof.errors.Base
public import Perennial.Proof.reflect.Base
public import Perennial.Proof.strconv.Base
public import Perennial.Proof.unicode.utf8.Base
public import Perennial.Proof.internal.fmtsort.Base
public import Perennial.Proof.internal.stringslite.Base
public import Perennial.Proof.internal.gomodel.Base
public import Perennial.Code.fmt
public import Perennial.GeneratedProof.fmt

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace fmt

/-! ## Decimals

What `%d`, `%v` and `%0Nd` write: `decimal z` and `decimalPad N z`, from the digits of a natural
number, `decimalNat`. Bytes are `w8`: `W8 48` is `0`, `W8 45` is `-`. -/

/-- The ASCII digit `'0' + d`, a digit for `d < 10`. -/
def digitByte (d : Nat) : w8 := W8 (48 + d)

/-- The decimal digits of `n`, most significant first, without leading zeros (`"0"` for `0`). -/
def decimalNat (n : Nat) : GoString :=
  (if n < 10 then [] else decimalNat (n / 10)) ++ [digitByte (n % 10)]
termination_by n
decreasing_by omega

/-- The decimal of `z`, with a leading `-` if `z` is negative: what `%d` and `%v` write. -/
def decimal (z : Int) : GoString :=
  if z < 0 then W8 45 :: decimalNat z.natAbs else decimalNat z.natAbs

/-- `s` with leading `'0'`s up to length `n` (`s` itself if it is at least that long). -/
def padZeros (n : Nat) (s : GoString) : GoString :=
  List.replicate (n - s.length) (W8 48) ++ s

/-- What `%0Nd` writes for `N = w`: the decimal of `z` with leading zeros up to width `w`, the
sign of a negative `z` before the zeros. -/
def decimalPad (w : Nat) (z : Int) : GoString :=
  if z < 0 then W8 45 :: padZeros (w - 1) (decimalNat z.natAbs)
  else padZeros w (decimalNat z.natAbs)

theorem decimalNat_eq (n : Nat) :
    decimalNat n = (if n < 10 then [] else decimalNat (n / 10)) ++ [digitByte (n % 10)] := by
  rw [decimalNat]

theorem decimalNat_of_lt {n : Nat} (h : n < 10) : decimalNat n = [digitByte n] := by
  rw [decimalNat_eq, ite_eq_left h, Nat.mod_eq_of_lt h]; rfl

theorem decimalNat_of_ge {n : Nat} (h : 10 ≤ n) :
    decimalNat n = decimalNat (n / 10) ++ [digitByte (n % 10)] := by
  rw [decimalNat_eq, ite_eq_right (by omega)]

theorem decimalNat_ne_nil (n : Nat) : decimalNat n ≠ [] := by
  rw [decimalNat_eq]; simp

theorem length_decimalNat_pos (n : Nat) : 0 < (decimalNat n).length :=
  List.length_pos_iff.mpr (decimalNat_ne_nil n)

/-- The decimal of `n < 10^k` has at most `k` digits (`k ≥ 1`). -/
theorem length_decimalNat_le (n k : Nat) (hk : 1 ≤ k) (h : n < 10 ^ k) :
    (decimalNat n).length ≤ k := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    by_cases hn : n < 10
    · rw [decimalNat_of_lt hn]; simpa using hk
    · rw [decimalNat_of_ge (by omega)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : 1 ≤ k' := by
        rcases k' with _ | k'
        · simp at h; omega
        · omega
      have h' : n / 10 < 10 ^ k' := by
        rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      have := ih (n / 10) (by omega) k' hk' h'
      simp; omega

theorem digitByte_mem_range {d : Nat} (h : d < 10) :
    48 ≤ uint.Z (digitByte d) ∧ uint.Z (digitByte d) ≤ 57 := by
  unfold digitByte; constructor <;> word

/-- Every byte of a decimal is a digit, `'0'` to `'9'`. -/
theorem decimalNat_digits (n : Nat) :
    ∀ c ∈ decimalNat n, 48 ≤ uint.Z c ∧ uint.Z c ≤ 57 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc
    rw [decimalNat_eq] at hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · split at hc
      · simp at hc
      · exact ih (n / 10) (by omega) c hc
    · exact digitByte_mem_range (Nat.mod_lt _ (by omega))

theorem length_padZeros (n : Nat) (s : GoString) :
    (padZeros n s).length = max n s.length := by
  simp [padZeros]; omega

theorem padZeros_of_le {n : Nat} {s : GoString} (h : n ≤ s.length) : padZeros n s = s := by
  simp [padZeros, Nat.sub_eq_zero_of_le h]

theorem decimal_of_nonneg {z : Int} (h : 0 ≤ z) : decimal z = decimalNat z.toNat := by
  simp only [decimal, show ¬ z < 0 by omega, ↓reduceIte]
  congr 1; omega

theorem decimal_natCast (n : Nat) : decimal (n : Int) = decimalNat n := by
  simp [decimal]

theorem decimalPad_of_nonneg {z : Int} (w : Nat) (h : 0 ≤ z) :
    decimalPad w z = padZeros w (decimal z) := by
  simp only [decimalPad, decimal, show ¬ z < 0 by omega, ↓reduceIte]

theorem decimalPad_zero (z : Int) : decimalPad 0 z = decimal z := by
  unfold decimalPad decimal padZeros
  split <;> simp

/-! The order of zero-padded decimals. -/

/-- The last `k` decimal digits of `n`, most significant first. -/
def fixedDigits : Nat → Nat → GoString
  | 0, _ => []
  | k + 1, n => digitByte (n / 10 ^ k % 10) :: fixedDigits k n

theorem fixedDigits_zero (k : Nat) : fixedDigits k 0 = List.replicate k (W8 48) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [fixedDigits, ih, List.replicate_succ, digitByte]

theorem fixedDigits_succ_snoc (k n : Nat) :
    fixedDigits (k + 1) n = fixedDigits k (n / 10) ++ [digitByte (n % 10)] := by
  induction k with
  | zero => simp [fixedDigits]
  | succ k ih =>
    rw [fixedDigits, ih, fixedDigits, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    rfl

theorem padZeros_decimalNat (k n : Nat) (h : n < 10 ^ (k + 1)) :
    padZeros (k + 1) (decimalNat n) = fixedDigits (k + 1) n := by
  induction k generalizing n with
  | zero =>
    simp at h
    rw [decimalNat_of_lt h, padZeros_of_le (by simp)]
    simp [fixedDigits, Nat.mod_eq_of_lt h]
  | succ k ih =>
    rw [fixedDigits_succ_snoc]
    by_cases hn : n < 10
    · rw [decimalNat_of_lt hn, Nat.div_eq_of_lt hn, fixedDigits_zero]
      simp [padZeros, Nat.mod_eq_of_lt hn, List.replicate_succ]
    · rw [decimalNat_of_ge (by omega)]
      have h' : n / 10 < 10 ^ (k + 1) := by
        rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      rw [← ih (n / 10) h']
      have := length_decimalNat_le (n / 10) (k + 1) (by omega) h'
      simp only [padZeros, List.length_append, List.length_singleton, List.append_assoc]
      congr 2
      omega

theorem fixedDigits_lt (k : Nat) :
    ∀ a b : Nat, a % 10 ^ k < b % 10 ^ k → go.GoStringLt (fixedDigits k a) (fixedDigits k b) := by
  induction k with
  | zero => intro a b h; simp [Nat.mod_one] at h
  | succ k ih =>
    intro a b h
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ] at h
    have ha : a % 10 ^ k < 10 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hb : b % 10 ^ k < 10 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
    have hda : a / 10 ^ k % 10 < 10 := Nat.mod_lt _ (by omega)
    have hdb : b / 10 ^ k % 10 < 10 := Nat.mod_lt _ (by omega)
    simp only [fixedDigits]
    by_cases hd : a / 10 ^ k % 10 < b / 10 ^ k % 10
    · apply List.Lex.rel
      unfold digitByte; word
    · have heq : a / 10 ^ k % 10 = b / 10 ^ k % 10 := by
        rcases Nat.lt_or_ge (b / 10 ^ k % 10) (a / 10 ^ k % 10) with h' | h'
        · exfalso
          have : 10 ^ k * (b / 10 ^ k % 10 + 1) ≤ 10 ^ k * (a / 10 ^ k % 10) :=
            Nat.mul_le_mul_left _ h'
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        · omega
      rw [heq]
      apply List.Lex.cons
      apply ih
      rw [heq] at h
      omega

/-- Zero-padded decimals of width `N` compare as the numbers: for `a < b < 10^N`, the bytes of
`%0Nd` of `a` are lexicographically less than those of `b` (`go.GoStringLt`, the order of
`strings.Compare` and `bytes.Compare`). -/
theorem padZeros_decimalNat_lt (N a b : Nat) (hab : a < b) (hb : b < 10 ^ N) :
    go.GoStringLt (padZeros N (decimalNat a)) (padZeros N (decimalNat b)) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by rcases N with _ | N <;> simp at hb ⊢; omega⟩
  rw [padZeros_decimalNat k a (by omega), padZeros_decimalNat k b hb]
  apply fixedDigits_lt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb]
  exact hab

/-- `padZeros_decimalNat_lt` for integers: for `0 ≤ a < b < 10^N`, `%0Nd` of `a` is
lexicographically less than `%0Nd` of `b`. -/
theorem padZeros_decimal_lt (N : Nat) (a b : Int) (ha : 0 ≤ a) (hab : a < b)
    (hb : b < 10 ^ N) :
    go.GoStringLt (padZeros N (decimal a)) (padZeros N (decimal b)) := by
  rw [decimal_of_nonneg ha, decimal_of_nonneg (by omega)]
  have h10 : ((10 ^ N : Nat) : Int) = 10 ^ N := Int.natCast_pow 10 N
  exact padZeros_decimalNat_lt N _ _ (by omega) (by omega)

/-! ## Hexadecimals

What `%x` writes for an integer: `hexadecimal z`, from the lowercase hexadecimal digits of a
natural number, `hexNat`. -/

/-- The lowercase hexadecimal digit of `d < 16`: `'0' + d` below 10, `'a' + (d - 10)` above. -/
def hexDigitByte (d : Nat) : w8 := if d < 10 then W8 (48 + d) else W8 (97 + (d - 10))

/-- The lowercase hexadecimal digits of `n`, most significant first, without leading zeros
(`"0"` for `0`). -/
def hexNat (n : Nat) : GoString :=
  (if n < 16 then [] else hexNat (n / 16)) ++ [hexDigitByte (n % 16)]
termination_by n
decreasing_by omega

/-- The lowercase hexadecimal of `z`, without a `0x` prefix, with a leading `-` if `z` is
negative: what `%x` writes. -/
def hexadecimal (z : Int) : GoString :=
  if z < 0 then W8 45 :: hexNat z.natAbs else hexNat z.natAbs

theorem hexNat_eq (n : Nat) :
    hexNat n = (if n < 16 then [] else hexNat (n / 16)) ++ [hexDigitByte (n % 16)] := by
  rw [hexNat]

theorem hexNat_of_lt {n : Nat} (h : n < 16) : hexNat n = [hexDigitByte n] := by
  rw [hexNat_eq, ite_eq_left h, Nat.mod_eq_of_lt h]; rfl

theorem hexNat_of_ge {n : Nat} (h : 16 ≤ n) :
    hexNat n = hexNat (n / 16) ++ [hexDigitByte (n % 16)] := by
  rw [hexNat_eq, ite_eq_right (by omega)]

theorem hexNat_ne_nil (n : Nat) : hexNat n ≠ [] := by
  rw [hexNat_eq]; simp

/-- The hexadecimal of `n < 16^k` has at most `k` digits (`k ≥ 1`). -/
theorem length_hexNat_le (n k : Nat) (hk : 1 ≤ k) (h : n < 16 ^ k) :
    (hexNat n).length ≤ k := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    by_cases hn : n < 16
    · rw [hexNat_of_lt hn]; simpa using hk
    · rw [hexNat_of_ge (by omega)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : 1 ≤ k' := by
        rcases k' with _ | k'
        · simp at h; omega
        · omega
      have h' : n / 16 < 16 ^ k' := by
        rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      have := ih (n / 16) (by omega) k' hk' h'
      simp; omega

/-- The hexadecimal of an integer of magnitude below `2^64` (any value of Go's integer types) has
at most 16 digits, and so at most 17 bytes with the sign. -/
theorem length_hexadecimal_le (z : Int) (h : z.natAbs < 2 ^ 64) :
    (hexadecimal z).length ≤ 17 := by
  have := length_hexNat_le z.natAbs 16 (by omega) (by simpa using h)
  unfold hexadecimal; split <;> simp <;> omega

/-- The hexadecimal of a non-negative integer below `2^64` has at most 16 bytes. -/
theorem length_hexadecimal_le_of_nonneg (z : Int) (h0 : 0 ≤ z) (h : z < 2 ^ 64) :
    (hexadecimal z).length ≤ 16 := by
  have := length_hexNat_le z.natAbs 16 (by omega) (by omega)
  unfold hexadecimal; rw [ite_eq_right (by omega)]; exact this

/-! Tests of the hexadecimals. -/

example : hexadecimal 0 = go!"0" := by
  simp [hexadecimal, hexNat_eq, hexDigitByte]
example : hexadecimal 255 = go!"ff" := by
  simp [hexadecimal, hexNat_eq, hexDigitByte]
example : hexadecimal (-255) = go!"-ff" := by
  simp [hexadecimal, hexNat_eq, hexDigitByte]
example : hexadecimal 0x694d71ddd3a1f00d = go!"694d71ddd3a1f00d" := by
  simp [hexadecimal, hexNat_eq, hexDigitByte]
example : hexadecimal (-2 ^ 63) = go!"-8000000000000000" := by
  simp [hexadecimal, hexNat_eq, hexDigitByte]

/-! Upper-case hexadecimal digits, and the digits of an integer in base 10 or 16 zero-padded to a
width, as Go's `fmtInteger` writes them. -/

/-- The uppercase hexadecimal digit of `d < 16`: `'0' + d` below 10, `'A' + (d - 10)` above. -/
def hexDigitByteU (d : Nat) : w8 := if d < 10 then W8 (48 + d) else W8 (65 + (d - 10))

/-- The uppercase hexadecimal digits of `n`, most significant first, without leading zeros. -/
def hexNatU (n : Nat) : GoString :=
  (if n < 16 then [] else hexNatU (n / 16)) ++ [hexDigitByteU (n % 16)]
termination_by n
decreasing_by omega

/-- The digits of `n` in base `base`: hexadecimal for 16 (uppercase if `upper`), decimal
otherwise. -/
def digitsIn (base : Nat) (upper : Bool) (n : Nat) : GoString :=
  if base = 16 then (if upper then hexNatU n else hexNat n) else decimalNat n

/-- What `fmtInteger` writes for the width `w` of zero padding (`%0Nd`; 0 for none): the digits
of `z` in base `base` (`digitsIn`) with leading zeros up to width `w`, the sign of a negative `z`
before the zeros (and counted in the width). `intOut base w z` for lowercase digits
(`widthPad_false`). -/
def widthPad (base : Nat) (upper : Bool) (w : Nat) (z : Int) : GoString :=
  if z < 0 then W8 45 :: padZeros (w - 1) (digitsIn base upper z.natAbs)
  else padZeros w (digitsIn base upper z.natAbs)


/-- The hexadecimal digit of `d < 16`, uppercase if `upper`. -/
def hexDigitByteB (upper : Bool) (d : Nat) : w8 :=
  if upper then hexDigitByteU d else hexDigitByte d

/-- The hexadecimal digits of `n`, uppercase if `upper`. -/
def hexNatB (upper : Bool) (n : Nat) : GoString :=
  if upper then hexNatU n else hexNat n

theorem hexNatU_eq (n : Nat) :
    hexNatU n = (if n < 16 then [] else hexNatU (n / 16)) ++ [hexDigitByteU (n % 16)] := by
  rw [hexNatU]

theorem hexNatU_of_lt {n : Nat} (h : n < 16) : hexNatU n = [hexDigitByteU n] := by
  rw [hexNatU_eq, ite_eq_left h, Nat.mod_eq_of_lt h]; rfl

theorem hexNatU_of_ge {n : Nat} (h : 16 ≤ n) :
    hexNatU n = hexNatU (n / 16) ++ [hexDigitByteU (n % 16)] := by
  rw [hexNatU_eq, ite_eq_right (by omega)]

theorem hexNatU_ne_nil (n : Nat) : hexNatU n ≠ [] := by
  rw [hexNatU_eq]; simp

/-- The uppercase hexadecimal of `n < 16^k` has at most `k` digits (`k ≥ 1`). -/
theorem length_hexNatU_le (n k : Nat) (hk : 1 ≤ k) (h : n < 16 ^ k) :
    (hexNatU n).length ≤ k := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    by_cases hn : n < 16
    · rw [hexNatU_of_lt hn]; simpa using hk
    · rw [hexNatU_of_ge (by omega)]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk' : 1 ≤ k' := by
        rcases k' with _ | k'
        · simp at h; omega
        · omega
      have h' : n / 16 < 16 ^ k' := by
        rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      have := ih (n / 16) (by omega) k' hk' h'
      simp only [List.length_append, List.length_singleton]
      omega

theorem hexNatB_of_lt (upper : Bool) {n : Nat} (h : n < 16) :
    hexNatB upper n = [hexDigitByteB upper n] := by
  cases upper
  · exact hexNat_of_lt h
  · exact hexNatU_of_lt h

theorem hexNatB_of_ge (upper : Bool) {n : Nat} (h : 16 ≤ n) :
    hexNatB upper n = hexNatB upper (n / 16) ++ [hexDigitByteB upper (n % 16)] := by
  cases upper
  · exact hexNat_of_ge h
  · exact hexNatU_of_ge h

theorem hexNatB_ne_nil (upper : Bool) (n : Nat) : hexNatB upper n ≠ [] := by
  cases upper
  · exact hexNat_ne_nil n
  · exact hexNatU_ne_nil n

theorem digitsIn_16 (upper : Bool) (n : Nat) : digitsIn 16 upper n = hexNatB upper n := by
  cases upper <;> rfl

/-! ## The output of `Sprintf`

`SprintfOut format args out`: `out` is a possible result of the model printer's `doPrintf`
(`goose/model/overlay/fmt/printmodel.go`) on `format` and the arguments `args`. Bytes are `w8`:
`W8 37` is `%`, `W8 115` is `s`, `W8 100` is `d`, `W8 118` is `v`, `W8 120` is `x`, `W8 48` is
`0`. -/

/-- The width of `%0Nd` read from `f` (after the `0`) with `w` read so far, and the rest of `f`:
digits are read while the width so far is at most `10^6`, as in the model's `intVerb`. -/
def scanWidth (w : Nat) : GoString → Nat × GoString
  | [] => (w, [])
  | c :: r =>
    if 48 ≤ uint.Z c ∧ uint.Z c ≤ 57 ∧ w ≤ 1000000 then scanWidth (w * 10 + (uint.nat c - 48)) r
    else (w, c :: r)

/-- The integer directive at the start of `f` (the format after a `%`), as the model's `intVerb`
reads it: its width and the rest of the format. `%d` and `%v` have width 0; `%0Nd` has a
width `N` of one or more digits, at most `10^6`. -/
def parseIntVerb : GoString → Option (Nat × GoString)
  | [] => none
  | c :: f =>
    if c = W8 100 ∨ c = W8 118 then some (0, f)
    else if c = W8 48 then
      match scanWidth 0 f with
      | (w, d :: rest) =>
        if (d :: rest).length < f.length ∧ d = W8 100 ∧ w ≤ 1000000 then some (w, rest) else none
      | (_, []) => none
    else none

/-! Tests of `parseIntVerb`. -/

example : parseIntVerb go!"d" = some (0, []) := by decide
example : parseIntVerb go!"v/x" = some (0, go!"/x") := by decide
example : parseIntVerb go!"05d" = some (5, []) := by decide
example : parseIntVerb go!"016dx" = some (16, go!"x") := by decide
example : parseIntVerb go!"0d" = none := by decide
example : parseIntVerb go!"05v" = none := by decide
example : parseIntVerb go!"5d" = none := by decide

/-- The hexadecimal directive at the start of `f` (the format after a `%`), as the model's `hexVerb`
reads it: whether its digits are upper-case, its width, and the rest of the format. `%x` and `%X`
have width 0; `%0Nx` and `%0NX` have a width `N` of one or more digits, at most `10^6`, read as
`parseIntVerb` reads `%0Nd`'s. -/
def parseHexVerb : GoString → Option (Bool × Nat × GoString)
  | [] => none
  | c :: f =>
    if c = W8 120 ∨ c = W8 88 then some (decide (c = W8 88), 0, f)
    else if c = W8 48 then
      match scanWidth 0 f with
      | (w, d :: rest) =>
        if (d :: rest).length < f.length ∧ (d = W8 120 ∨ d = W8 88) ∧ w ≤ 1000000 then
          some (decide (d = W8 88), w, rest)
        else none
      | (_, []) => none
    else none

/-! Tests of `parseHexVerb`. -/

example : parseHexVerb go!"x" = some (false, 0, []) := by decide
example : parseHexVerb go!"X/" = some (true, 0, go!"/") := by decide
example : parseHexVerb go!"02X" = some (true, 2, []) := by decide
example : parseHexVerb go!"016x-" = some (false, 16, go!"-") := by decide
example : parseHexVerb go!"0x" = none := by decide
example : parseHexVerb go!"02d" = none := by decide
example : parseHexVerb go!"2X" = none := by decide

/-- No directive is both an integer one and a hexadecimal one. -/
theorem parseHexVerb_none_of_parseIntVerb {f : GoString} {p : Nat × GoString}
    (h : parseIntVerb f = some p) : parseHexVerb f = none := by
  cases f with
  | nil => rfl
  | cons c f =>
    simp only [parseIntVerb] at h
    simp only [parseHexVerb]
    by_cases hdv : c = W8 100 ∨ c = W8 118
    · have hx : ¬ (c = W8 120 ∨ c = W8 88) := by rcases hdv with rfl | rfl <;> decide
      have h0 : c ≠ W8 48 := by rcases hdv with rfl | rfl <;> decide
      simp only [hx, h0, ↓reduceIte]
    · simp only [hdv, ↓reduceIte] at h
      by_cases h0 : c = W8 48
      · subst h0
        have hx : ¬ ((W8 48 : w8) = W8 120 ∨ (W8 48 : w8) = W8 88) := by decide
        simp only [↓reduceIte, hx] at h ⊢
        revert h
        generalize scanWidth 0 f = sw
        obtain ⟨w, l⟩ := sw
        cases l with
        | nil => intro h; cases h
        | cons d rest =>
          simp only
          intro h
          by_cases hd : d = W8 100
          · subst hd
            have hx' : ¬ ((W8 100 : w8) = W8 120 ∨ (W8 100 : w8) = W8 88) := by decide
            simp only [hx', false_and, and_false, ↓reduceIte]
          · simp only [hd, false_and, and_false, ↓reduceIte] at h; cases h
      · simp only [h0, ↓reduceIte] at h; cases h

/-- `%x`'s output, `widthPad` in base 16 lowercase without width, is `hexadecimal`. -/
theorem widthPad_hex_false_zero (z : Int) : widthPad 16 false 0 z = hexadecimal z := by
  unfold widthPad hexadecimal digitsIn
  split <;> simp [padZeros]

/-- One of Go's ten (predeclared) integer types, which the model of `Sprintf` formats. -/
def IsIntType [GooseExts] (t : go.GoType) : Prop :=
  t = go.int ∨ t = go.int64 ∨ t = go.int32 ∨ t = go.int16 ∨ t = go.int8 ∨
  t = go.uint ∨ t = go.uint64 ∨ t = go.uint32 ∨ t = go.uint16 ∨ t = go.uint8

/-- `t` has none of the methods Go's formatting calls (`handleMethods`: `Format` of
`fmt.Formatter`, `GoString` of `fmt.GoStringer`, `Error` of `error`, `String` of `fmt.Stringer`),
whatever their signatures. -/
def NoFmtMethods [GooseExts] [GoLocalContext] [GoSemanticsFunctions] (t : go.GoType) : Prop :=
  methodSet t !! go!"Format" = none ∧ methodSet t !! go!"GoString" = none ∧
  methodSet t !! go!"Error" = none ∧ methodSet t !! go!"String" = none

/-- A type whose values the model of `Sprintf` formats as integers: one of Go's ten integer
types, or a type whose underlying type is one of them and that has no formatting method
(`NoFmtMethods`), such as `type LeaseID int64`. -/
def IsIntArgType [GooseExts] [GoLocalContext] [GoSemanticsFunctions] (t : go.GoType) : Prop :=
  IsIntType t ∨ (IsIntType (underlying t) ∧ NoFmtMethods t)

/-- A type whose values the model of `Sprintf` formats as strings (`%s`, `%v`): `string`, or a
type whose underlying type is `string` and that has no formatting method (`NoFmtMethods`), such
as `type UID string`. (No integer type has `string` as its underlying type; `¬ IsIntType t` says
so here, sparing the lemmas the semantics' facts about `underlying`.) -/
def IsStrArgType [GooseExts] [GoLocalContext] [GoSemanticsFunctions] (t : go.GoType) : Prop :=
  t = go.string ∨ (¬ IsIntType t ∧ underlying t = go.string ∧ NoFmtMethods t)

/-- `StrArgValue ii x`: the interface `ii` holds the string `x`, of type `string` or of a named
string type without formatting methods (whose values are those of `string`,
`CoreSemantics.convert_underlying`). -/
def StrArgValue [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] (ii : GoInterfaceOk)
    (x : GoString) : Prop :=
  IsStrArgType ii.ty ∧ ii.v = #x

/-- `IntArgValue ii z`: the interface `ii` holds the integer `z`, of one of Go's integer types
(signed for `int`, ..., `int8`, unsigned for `uint`, ..., `uint8`), or of a type whose
underlying type is one of them and that has no formatting method (`named`: its value is that of
the underlying type, `CoreSemantics.convert_underlying`). -/
inductive IntArgValue [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] :
    GoInterfaceOk → Int → Prop
  | int (n : w64) : IntArgValue (interface.mk go.int #n) (sint.Z n)
  | int64 (n : w64) : IntArgValue (interface.mk go.int64 #n) (sint.Z n)
  | int32 (n : w32) : IntArgValue (interface.mk go.int32 #n) (sint.Z n)
  | int16 (n : w16) : IntArgValue (interface.mk go.int16 #n) (sint.Z n)
  | int8 (n : w8) : IntArgValue (interface.mk go.int8 #n) (sint.Z n)
  | uint (n : w64) : IntArgValue (interface.mk go.uint #n) (uint.Z n)
  | uint64 (n : w64) : IntArgValue (interface.mk go.uint64 #n) (uint.Z n)
  | uint32 (n : w32) : IntArgValue (interface.mk go.uint32 #n) (uint.Z n)
  | uint16 (n : w16) : IntArgValue (interface.mk go.uint16 #n) (uint.Z n)
  | uint8 (n : w8) : IntArgValue (interface.mk go.uint8 #n) (uint.Z n)
  | named (t : go.GoType) (v : val) (z : Int) :
      ¬ IsIntType t → IsIntType (underlying t) → NoFmtMethods t →
      IntArgValue (interface.mk (underlying t) v) z → IntArgValue (interface.mk t v) z

theorem IntArgValue.cast [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {ii : GoInterfaceOk} {z z' : Int}
    (h : IntArgValue ii z) (e : z = z') : IntArgValue ii z' := e ▸ h

/-! Inversions of `IntArgValue`: the value of an interface of an integer type. -/

theorem IntArgValue.of_int [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.int v) z) : ∃ n : w64, v = #n ∧ z = sint.Z n := by
  generalize hii : interface.mk go.int v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_int64 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.int64 v) z) : ∃ n : w64, v = #n ∧ z = sint.Z n := by
  generalize hii : interface.mk go.int64 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_int32 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.int32 v) z) : ∃ n : w32, v = #n ∧ z = sint.Z n := by
  generalize hii : interface.mk go.int32 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_int16 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.int16 v) z) : ∃ n : w16, v = #n ∧ z = sint.Z n := by
  generalize hii : interface.mk go.int16 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_int8 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.int8 v) z) : ∃ n : w8, v = #n ∧ z = sint.Z n := by
  generalize hii : interface.mk go.int8 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_uint [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.uint v) z) : ∃ n : w64, v = #n ∧ z = uint.Z n := by
  generalize hii : interface.mk go.uint v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_uint64 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.uint64 v) z) : ∃ n : w64, v = #n ∧ z = uint.Z n := by
  generalize hii : interface.mk go.uint64 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_uint32 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.uint32 v) z) : ∃ n : w32, v = #n ∧ z = uint.Z n := by
  generalize hii : interface.mk go.uint32 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_uint16 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.uint16 v) z) : ∃ n : w16, v = #n ∧ z = uint.Z n := by
  generalize hii : interface.mk go.uint16 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

theorem IntArgValue.of_uint8 [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {v : val} {z : Int}
    (h : IntArgValue (interface.mk go.uint8 v) z) : ∃ n : w8, v = #n ∧ z = uint.Z n := by
  generalize hii : interface.mk go.uint8 v = ii at h
  cases h <;> simp only [GoInterfaceOk.mk.injEq] at hii <;> obtain ⟨hty, rfl⟩ := hii <;>
    first | exact ⟨_, rfl, rfl⟩ | (exfalso; subst hty; simp_all [IsIntType]; done) |
      (exfalso; simp [go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64, go.uint32, go.uint16, go.uint8] at hty)

/-- At `%` followed by `f`, with arguments `args` left: whether the model formats the directive
(`%%`, `%s` or `%v` of an interface holding a string (`IsStrArgType`), an integer directive, `parseIntVerb`, of an
interface holding an integer, or a hexadecimal directive, `parseHexVerb`, of an interface holding an
integer); at any other directive the rest of the output is arbitrary. -/
def SimpleDirective [GooseExts] [GoLocalContext] [GoSemanticsFunctions] : GoString → List GoInterface → Prop
  | c :: f, args =>
      c = W8 37 ∨
      ((c = W8 115 ∨ c = W8 118) ∧ ∃ ii rest, args = interface.ok ii :: rest ∧ IsStrArgType ii.ty) ∨
      ((parseIntVerb (c :: f)).isSome ∧
        ∃ ii rest, args = interface.ok ii :: rest ∧ IsIntArgType ii.ty) ∨
      ((parseHexVerb (c :: f)).isSome ∧
        ∃ ii rest, args = interface.ok ii :: rest ∧ IsIntArgType ii.ty)
  | [], _ => False

/-- `SprintfOut format args out`: `out` is a possible result of `fmt.Sprintf(format, args...)`,
as the model of `Sprintf` formats it. Bytes other than `%` are copied, `%%` gives `%`, `%s` and
`%v` with an interface holding a string (`StrArgValue`) next give that string, `%d`, `%v` and `%0Nd` with an interface
holding an integer next give its (zero-padded) decimal, `%x`, `%X`, `%0Nx` and `%0NX` with an
interface holding an integer next give its (zero-padded, upper-case for `X`) hexadecimal; at any
other directive, and after the
format if arguments remain unused, the rest of the output is arbitrary. -/
inductive SprintfOut [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] :
    GoString → List GoInterface → GoString → Prop
  /-- The end of the format, every argument used: nothing more. -/
  | done : SprintfOut [] [] []
  /-- The end of the format, arguments unused: an arbitrary suffix (Go's `%!(EXTRA ...)`). -/
  | extra (a : GoInterface) (args : List GoInterface) (junk : GoString) :
      SprintfOut [] (a :: args) junk
  /-- A byte other than `%` is copied. -/
  | byte (c : w8) (f : GoString) (args : List GoInterface) (out : GoString) :
      c ≠ W8 37 → SprintfOut f args out → SprintfOut (c :: f) args (c :: out)
  /-- `%%` gives `%`. -/
  | percent (f : GoString) (args : List GoInterface) (out : GoString) :
      SprintfOut f args out → SprintfOut (W8 37 :: W8 37 :: f) args (W8 37 :: out)
  /-- `%s` of an interface holding the string `x` gives `x`, and consumes the argument. -/
  | str (ii : GoInterfaceOk) (x : GoString) (f : GoString) (args : List GoInterface)
      (out : GoString) :
      StrArgValue ii x → SprintfOut f args out →
      SprintfOut (W8 37 :: W8 115 :: f) (interface.ok ii :: args) (x ++ out)
  /-- `%v` of an interface holding the string `x` gives `x`, as `%s` does, and consumes the
  argument. -/
  | strV (ii : GoInterfaceOk) (x : GoString) (f : GoString) (args : List GoInterface)
      (out : GoString) :
      StrArgValue ii x → SprintfOut f args out →
      SprintfOut (W8 37 :: W8 118 :: f) (interface.ok ii :: args) (x ++ out)
  /-- An integer directive of width `w` (`%d`, `%v`: 0; `%0Nd`: `N`) of an interface holding the
  integer `z` gives `decimalPad w z`, and consumes the argument. -/
  | int (f rest : GoString) (w : Nat) (ii : GoInterfaceOk) (z : Int) (args : List GoInterface)
      (out : GoString) :
      parseIntVerb f = some (w, rest) → IntArgValue ii z → SprintfOut rest args out →
      SprintfOut (W8 37 :: f) (interface.ok ii :: args) (decimalPad w z ++ out)
  /-- A hexadecimal directive of width `w` (`%x`, `%X`: 0; `%0Nx`, `%0NX`: `N`), upper-case for `X`,
  of an interface holding the integer `z` gives `widthPad 16 upper w z` (no `0x`; a `-` if negative,
  before the zeros and counted in the width; `hexadecimal z` for `%x`, `widthPad_hex_false_zero`),
  and consumes the argument. -/
  | hex (f rest : GoString) (upper : Bool) (w : Nat) (ii : GoInterfaceOk) (z : Int)
      (args : List GoInterface) (out : GoString) :
      parseHexVerb f = some (upper, w, rest) → IntArgValue ii z → SprintfOut rest args out →
      SprintfOut (W8 37 :: f) (interface.ok ii :: args) (widthPad 16 upper w z ++ out)
  /-- Any other directive (or a trailing lone `%`): the rest of the output is arbitrary. -/
  | other (f : GoString) (args : List GoInterface) (junk : GoString) :
      ¬ SimpleDirective f args → SprintfOut (W8 37 :: f) args junk

/-! ### `[]byte` and `[]string` arguments

A caller that lends the memory of its `[]byte` and `[]string` arguments names it with `B`:
`B x = some (.bytes bs)` for an argument `x` of type `[]byte` holding `bs`, `B x = some (.strings ss)`
for one of type `[]string` holding `ss` (`fmt.bytesOwn` gives their ownership). `SprintfOutB B` is
`SprintfOut` with the directives the model formats exactly of such an argument; with `B` always
`none` it is `SprintfOut` (`SprintfOutB.toSprintfOut`). -/

/-- The contents of a slice argument lent for formatting (`fmt.bytesOwn`): the bytes of a `[]byte`,
or the elements of a `[]string`. -/
inductive Lent where
  | bytes (bs : GoString)
  | strings (ss : List GoString)

/-- The type of the slice whose contents are `L`: `[]byte` or `[]string`. -/
def Lent.ty [GooseExts] : Lent → go.GoType
  | .bytes _ => go.SliceType go.byte
  | .strings _ => go.SliceType go.string

/-- `%v` and `%s` of a `[]string` holding `ss`: its strings separated by spaces, in brackets
(`[a b c]`; `[]` for none), as Go's `printValue` prints it. -/
def stringsJoin (ss : List GoString) : GoString :=
  W8 91 :: ((ss.mapIdx fun k s => (if k = 0 then [] else [W8 32]) ++ s).flatten ++ [W8 93])

/-- The hexadecimal digit `d` (below 16), lowercase or uppercase (the model's `hexNibble`). -/
def hexNibbleByte (upper : Bool) (d : Nat) : w8 :=
  if d < 10 then W8 (48 + d) else if upper then W8 (65 + (d - 10)) else W8 (97 + (d - 10))

/-- `%v` and `%d` of a `[]byte` holding `bs`: its bytes in decimal, separated by spaces, in brackets
(`[1 2 3]`; `[]` for no byte): each byte's decimal, after a space but for the first. -/
def bytesDec (bs : GoString) : GoString :=
  W8 91 :: ((bs.mapIdx fun k c => (if k = 0 then [] else [W8 32]) ++ decimalPad 0 (uint.Z c)).flatten ++
    [W8 93])

/-- `%x` (`upper` false) and `%X` of a `[]byte` holding `bs`: two hexadecimal digits a byte. -/
def bytesHex (upper : Bool) (bs : GoString) : GoString :=
  bs.flatMap fun c => [hexNibbleByte upper (uint.nat c / 16), hexNibbleByte upper (uint.nat c % 16)]

theorem hexNibbleByte_eq (upper : Bool) (d : Nat) : hexNibbleByte upper d = hexDigitByteB upper d := by
  unfold hexNibbleByte hexDigitByteB hexDigitByteU hexDigitByte
  cases upper <;> simp

/-- `%02X` (`upper`) and `%02x` of a byte: its two hexadecimal digits, as `%X` and `%x` write each
byte of a `[]byte` (`bytesHex`). -/
theorem widthPad_hex_two_byte (upper : Bool) (b : w8) :
    widthPad 16 upper 2 (uint.Z b) = bytesHex upper [b] := by
  have hb : uint.nat b < 256 := by word
  have hz : ¬ uint.Z b < 0 := by word
  have hn : (uint.Z b).natAbs = uint.nat b := by word
  simp only [widthPad, hz, ↓reduceIte, hn, digitsIn_16, bytesHex, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, hexNibbleByte_eq]
  by_cases h16 : uint.nat b < 16
  · rw [hexNatB_of_lt upper h16, Nat.div_eq_of_lt h16, Nat.mod_eq_of_lt h16]
    simp [padZeros, hexDigitByteB, hexDigitByteU, hexDigitByte]
  · rw [hexNatB_of_ge upper (by omega), hexNatB_of_lt upper (by omega)]
    simp [padZeros]

/-- One byte below `0x80` as `strconv.Quote` writes it inside the quotes: `\"` and `\\`, the bytes
from `0x20` to `0x7E` themselves, `\a \b \f \n \r \t \v`, and `\xNN` for the other control bytes and
`0x7F`. -/
def quotedByte (c : w8) : GoString :=
  if c = W8 34 ∨ c = W8 92 then [W8 92, c]
  else if 32 ≤ uint.nat c ∧ uint.nat c ≤ 126 then [c]
  else if c = W8 7 then [W8 92, W8 97]
  else if c = W8 8 then [W8 92, W8 98]
  else if c = W8 12 then [W8 92, W8 102]
  else if c = W8 10 then [W8 92, W8 110]
  else if c = W8 13 then [W8 92, W8 114]
  else if c = W8 9 then [W8 92, W8 116]
  else if c = W8 11 then [W8 92, W8 118]
  else [W8 92, W8 120, hexNibbleByte false (uint.nat c / 16), hexNibbleByte false (uint.nat c % 16)]

/-- `%q` of a `[]byte` holding the ASCII bytes `bs` (`strconv.Quote(string(bs))`). -/
def quoteASCII (bs : GoString) : GoString :=
  W8 34 :: (bs.flatMap quotedByte ++ [W8 34])

/-- At `%` followed by `f`, with arguments `args` left: whether the model formats the directive as
the `[]byte` the caller lends (`B`): `%s`, `%v`, `%d`, `%x` or `%X` right after the `%`, or `%q` of
ASCII bytes. -/
def BytesSimple [GooseExts] (B : GoInterface → Option Lent) : GoString → List GoInterface → Prop
  | c :: _, x :: _ => ∃ ii bs, x = interface.ok ii ∧ ii.ty = go.SliceType go.byte ∧ B x = some (.bytes bs) ∧
      (c = W8 115 ∨ c = W8 118 ∨ c = W8 100 ∨ c = W8 120 ∨ c = W8 88 ∨
        (c = W8 113 ∧ ∀ b ∈ bs, uint.nat b < 128))
  | _, _ => False

theorem bytesSimple_nil [GooseExts] (B : GoInterface → Option Lent) (f : GoString) :
    ¬ BytesSimple B f [] := by
  cases f <;> simp [BytesSimple]

/-- At `%` followed by `f`, with arguments `args` left: whether the model formats the directive as
the `[]string` the caller lends (`B`): `%s` or `%v` right after the `%`. -/
def StringsSimple [GooseExts] (B : GoInterface → Option Lent) : GoString → List GoInterface → Prop
  | c :: _, x :: _ => ∃ ii ss, x = interface.ok ii ∧ ii.ty = go.SliceType go.string ∧
      B x = some (.strings ss) ∧ (c = W8 115 ∨ c = W8 118)
  | _, _ => False

theorem stringsSimple_nil [GooseExts] (B : GoInterface → Option Lent) (f : GoString) :
    ¬ StringsSimple B f [] := by
  cases f <;> simp [StringsSimple]

/-- `SprintfOutB B format args out`: `SprintfOut`, and of an argument `x` of type `[]byte` whose
bytes `bs` the caller lends (`B x = some (.bytes bs)`): `%s` gives `bs`, `%v` and `%d` `bytesDec bs`,
`%x` and `%X` `bytesHex`, `%q` of ASCII bytes `quoteASCII bs`; of an argument of type `[]string`
whose elements `ss` the caller lends (`B x = some (.strings ss)`): `%s` and `%v` give
`stringsJoin ss`; any other directive of either (flags, width, precision, `%q` of a byte from
`0x80`, `%q` of a `[]string`, ...) makes the rest of the output arbitrary. -/
inductive SprintfOutB [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
    (B : GoInterface → Option Lent) : GoString → List GoInterface → GoString → Prop
  | done : SprintfOutB B [] [] []
  | extra (a : GoInterface) (args : List GoInterface) (junk : GoString) :
      SprintfOutB B [] (a :: args) junk
  | byte (c : w8) (f : GoString) (args : List GoInterface) (out : GoString) :
      c ≠ W8 37 → SprintfOutB B f args out → SprintfOutB B (c :: f) args (c :: out)
  | percent (f : GoString) (args : List GoInterface) (out : GoString) :
      SprintfOutB B f args out → SprintfOutB B (W8 37 :: W8 37 :: f) args (W8 37 :: out)
  | str (ii : GoInterfaceOk) (x : GoString) (f : GoString) (args : List GoInterface)
      (out : GoString) :
      StrArgValue ii x → SprintfOutB B f args out →
      SprintfOutB B (W8 37 :: W8 115 :: f) (interface.ok ii :: args) (x ++ out)
  | strV (ii : GoInterfaceOk) (x : GoString) (f : GoString) (args : List GoInterface)
      (out : GoString) :
      StrArgValue ii x → SprintfOutB B f args out →
      SprintfOutB B (W8 37 :: W8 118 :: f) (interface.ok ii :: args) (x ++ out)
  | int (f rest : GoString) (w : Nat) (ii : GoInterfaceOk) (z : Int) (args : List GoInterface)
      (out : GoString) :
      parseIntVerb f = some (w, rest) → IntArgValue ii z → SprintfOutB B rest args out →
      SprintfOutB B (W8 37 :: f) (interface.ok ii :: args) (decimalPad w z ++ out)
  | hex (f rest : GoString) (upper : Bool) (w : Nat) (ii : GoInterfaceOk) (z : Int)
      (args : List GoInterface) (out : GoString) :
      parseHexVerb f = some (upper, w, rest) → IntArgValue ii z → SprintfOutB B rest args out →
      SprintfOutB B (W8 37 :: f) (interface.ok ii :: args) (widthPad 16 upper w z ++ out)
  /-- `%s` of a lent `[]byte` gives its bytes. -/
  | bytesS (ii : GoInterfaceOk) (bs f : GoString) (args : List GoInterface) (out : GoString) :
      ii.ty = go.SliceType go.byte → B (interface.ok ii) = some (.bytes bs) → SprintfOutB B f args out →
      SprintfOutB B (W8 37 :: W8 115 :: f) (interface.ok ii :: args) (bs ++ out)
  /-- `%v` and `%d` of a lent `[]byte` give `bytesDec`. -/
  | bytesV (c : w8) (ii : GoInterfaceOk) (bs f : GoString) (args : List GoInterface)
      (out : GoString) :
      (c = W8 118 ∨ c = W8 100) → ii.ty = go.SliceType go.byte → B (interface.ok ii) = some (.bytes bs) →
      SprintfOutB B f args out →
      SprintfOutB B (W8 37 :: c :: f) (interface.ok ii :: args) (bytesDec bs ++ out)
  /-- `%x` and `%X` of a lent `[]byte` give `bytesHex`. -/
  | bytesX (upper : Bool) (ii : GoInterfaceOk) (bs f : GoString) (args : List GoInterface)
      (out : GoString) :
      ii.ty = go.SliceType go.byte → B (interface.ok ii) = some (.bytes bs) → SprintfOutB B f args out →
      SprintfOutB B (W8 37 :: (if upper then W8 88 else W8 120) :: f) (interface.ok ii :: args)
        (bytesHex upper bs ++ out)
  /-- `%q` of a lent `[]byte` of ASCII bytes gives `quoteASCII`. -/
  | bytesQ (ii : GoInterfaceOk) (bs f : GoString) (args : List GoInterface) (out : GoString) :
      ii.ty = go.SliceType go.byte → B (interface.ok ii) = some (.bytes bs) → (∀ b ∈ bs, uint.nat b < 128) →
      SprintfOutB B f args out →
      SprintfOutB B (W8 37 :: W8 113 :: f) (interface.ok ii :: args) (quoteASCII bs ++ out)
  /-- `%s` and `%v` of a lent `[]string` give `stringsJoin`. -/
  | strs (c : w8) (ii : GoInterfaceOk) (ss : List GoString) (f : GoString) (args : List GoInterface)
      (out : GoString) :
      (c = W8 115 ∨ c = W8 118) → ii.ty = go.SliceType go.string →
      B (interface.ok ii) = some (.strings ss) → SprintfOutB B f args out →
      SprintfOutB B (W8 37 :: c :: f) (interface.ok ii :: args) (stringsJoin ss ++ out)
  | other (f : GoString) (args : List GoInterface) (junk : GoString) :
      ¬ SimpleDirective f args → ¬ BytesSimple B f args → ¬ StringsSimple B f args →
      SprintfOutB B (W8 37 :: f) args junk

/-- With no bytes lent, `SprintfOutB` is `SprintfOut`. -/
theorem SprintfOutB.toSprintfOut [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]
    {f : GoString} {args : List GoInterface} {out : GoString}
    (h : SprintfOutB (fun _ => none) f args out) : SprintfOut f args out := by
  induction h with
  | done => exact .done
  | extra a args junk => exact .extra a args junk
  | byte c f args out hc _ ih => exact .byte c f args out hc ih
  | percent f args out _ ih => exact .percent f args out ih
  | str ii x f args out hv _ ih => exact .str ii x f args out hv ih
  | strV ii x f args out hv _ ih => exact .strV ii x f args out hv ih
  | int f rest w ii z args out hp hv _ ih => exact .int f rest w ii z args out hp hv ih
  | hex f rest upper w ii z args out hp hv _ ih => exact .hex f rest upper w ii z args out hp hv ih
  | bytesS _ _ _ _ _ _ hB => cases hB
  | bytesV _ _ _ _ _ _ _ _ hB => cases hB
  | bytesX _ _ _ _ _ _ _ hB => cases hB
  | bytesQ _ _ _ _ _ _ hB => cases hB
  | strs _ _ _ _ _ _ _ _ hB => cases hB
  | other f args junk hs _ _ => exact .other f args junk hs

section bytes_inv
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] {B : GoInterface → Option Lent}

theorem SprintfOutB.done_inv {out : GoString} (h : SprintfOutB B [] [] out) : out = [] := by
  cases h
  rfl

/-- A byte other than `%` is copied. -/
theorem SprintfOutB.byte_inv {c : w8} {f : GoString} {args : List GoInterface} {out : GoString}
    (hc : c ≠ W8 37) (h : SprintfOutB B (c :: f) args out) :
    ∃ out', out = c :: out' ∧ SprintfOutB B f args out' := by
  generalize hF : c :: f = F at h
  cases h
  case byte c' f' _ out' _ h' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨rfl, rfl⟩ := hF
    exact ⟨out', rfl, h'⟩
  all_goals first
    | (cases hF; done)
    | (simp only [List.cons.injEq] at hF; exact absurd hF.1 hc)

/-- **`%q` of a lent `[]byte` of ASCII bytes gives `quoteASCII bs`** (`strconv.Quote(string(bs))`),
and consumes the argument: the caller's way to read off the output of, e.g., `Fprintf(w, "%q",
b)`. -/
theorem SprintfOutB.bytesQ_inv {ii : GoInterfaceOk} {bs f : GoString} {args : List GoInterface}
    {out : GoString} (hty : ii.ty = go.SliceType go.byte) (hB : B (interface.ok ii) = some (.bytes bs))
    (ha : ∀ b ∈ bs, uint.nat b < 128)
    (h : SprintfOutB B (W8 37 :: W8 113 :: f) (interface.ok ii :: args) out) :
    ∃ out', out = quoteASCII bs ++ out' ∧ SprintfOutB B f args out' := by
  generalize hF : W8 37 :: W8 113 :: f = F at h
  generalize hA : interface.ok ii :: args = A at h
  cases h
  case bytesQ ii' bs' f' args' out' _ hB' _ h' =>
    simp only [List.cons.injEq] at hF hA
    obtain ⟨-, -, rfl⟩ := hF
    obtain ⟨hA1, rfl⟩ := hA
    cases hA1
    rw [hB] at hB'
    cases hB'
    exact ⟨out', rfl, h'⟩
  case other f' args' junk _ hBS _ =>
    exfalso
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    subst hA
    exact hBS ⟨ii, bs, rfl, hty, hB, .inr (.inr (.inr (.inr (.inr ⟨rfl, ha⟩))))⟩
  case int f0 rest w ii0 z args0 out0 hp _ _ =>
    exfalso
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    revert hp
    simp [parseIntVerb]
  case hex f0 rest upper w ii0 z args0 out0 hp _ _ =>
    exfalso
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    revert hp
    simp [parseHexVerb]
  case bytesV c0 ii0 bs0 f0 args0 out0 hc _ _ _ =>
    exfalso
    simp only [List.cons.injEq] at hF
    rcases hc with rfl | rfl <;> exact absurd hF.2.1 (by decide)
  case bytesX upper ii0 bs0 f0 args0 out0 _ _ _ =>
    exfalso
    simp only [List.cons.injEq] at hF
    cases upper <;> exact absurd hF.2.1 (by decide)
  all_goals exfalso
  all_goals simp_all (config := { decide := true })

/-- `Sprintf("%q", b)` of a lent `[]byte` `b` of ASCII bytes is `quoteASCII bs`. -/
theorem SprintfOutB.q_ascii {ii : GoInterfaceOk} {bs : GoString} {out : GoString}
    (hty : ii.ty = go.SliceType go.byte) (hB : B (interface.ok ii) = some (.bytes bs))
    (ha : ∀ b ∈ bs, uint.nat b < 128)
    (h : SprintfOutB B [W8 37, W8 113] [interface.ok ii] out) : out = quoteASCII bs := by
  obtain ⟨out', rfl, h'⟩ := SprintfOutB.bytesQ_inv hty hB ha h
  rw [SprintfOutB.done_inv h', List.append_nil]

end bytes_inv

/-- The arguments' dynamic types tell the truth about `string`s: an argument whose dynamic type
is `string` holds a string. (Go's typing guarantees it; a `GoInterface` does not.) -/
def StringArgsWf [GooseExts] [GoGlobalContext] (args : List GoInterface) : Prop :=
  ∀ ii, interface.ok ii ∈ args → ii.ty = go.string → ∃ x : GoString, ii.v = #x

/-- One of Go's predeclared basic types (`string`, `bool`, the integer and floating-point
types; not the complex types, which the semantics does not model: it has no complex values and
does not say what their underlying types are, which `TypeAssertUnderlying2` would need). These
have no methods, so Go's formatting of such an argument calls no
`Error()`, `String()`, `Format` or `GoString` method: the models of `Sprintf`, `Errorf` and
`Printf`, which never call an argument's methods, are faithful only for such arguments. (A
named type, even one whose underlying type is basic, is not a predeclared type: `go.int` is
`go.Named "int" []`.) -/
def IsBasicType [GooseExts] (t : go.GoType) : Prop :=
  t = go.string ∨ t = go.bool ∨ IsIntType t ∨ t = go.uintptr ∨ t = go.float32 ∨
  t = go.float64

/-- An argument's dynamic type tells the truth about its value, for the types the model of
`Sprintf` formats: a `string` holds a string, an integer type (`IsIntArgType`) an integer of its
size (Go's typing guarantees it; a `GoInterface` does not); and the type is a predeclared basic
type (`IsBasicType`), a named integer type without formatting methods (`IsIntArgType`), or a
named string type without formatting methods holding a string (`IsStrArgType`), so that Go
calls no method of the argument while formatting it. -/
def ArgWf [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] (ii : GoInterfaceOk) : Prop :=
  (ii.ty = go.string → ∃ x : GoString, ii.v = #x) ∧ (IsIntArgType ii.ty → ∃ z, IntArgValue ii z) ∧
  (IsBasicType ii.ty ∨ IsIntArgType ii.ty ∨ (IsStrArgType ii.ty ∧ ∃ x : GoString, ii.v = #x))

/-- Every argument is `nil` or well-formed (`ArgWf`): what `wp_Sprintf`, `wp_Errorf` and
`wp_Printf` need of the arguments. -/
def ArgsWf [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions] (args : List GoInterface) : Prop :=
  ∀ ii, interface.ok ii ∈ args → ArgWf ii

section prefix_lemmas
variable [GooseExts] [GoLocalContext] [GoGlobalContext] [GoSemanticsFunctions]

theorem StringArgsWf.nil : StringArgsWf ([] : List GoInterface) := by
  intro ii h; simp at h

theorem StringArgsWf.cons_string (x : GoString) (args : List GoInterface)
    (h : StringArgsWf args) : StringArgsWf (interface.mkOk go.string #x :: args) := by
  intro ii hmem hty
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact ⟨x, rfl⟩
  · exact h ii hmem hty

theorem StringArgsWf.cons_other (t : go.GoType) (v : val) (args : List GoInterface)
    (ht : t ≠ go.string) (h : StringArgsWf args) :
    StringArgsWf (interface.mkOk t v :: args) := by
  intro ii hmem hty
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact absurd hty ht
  · exact h ii hmem hty

/-! `ArgsWf` of argument lists. -/

theorem IntArgValue.isIntArgType {ii : GoInterfaceOk} {z : Int} (h : IntArgValue ii z) :
    IsIntArgType ii.ty := by
  cases h with
  | named t v z ht hu hm _ => exact Or.inr ⟨hu, hm⟩
  | _ => left; simp [IsIntType]

theorem not_isIntType_string : ¬ IsIntType go.string := by
  simp [IsIntType, go.string, go.int, go.int64, go.int32, go.int16, go.int8, go.uint, go.uint64,
    go.uint32, go.uint16, go.uint8]

theorem not_isIntArgType_string [go.string ↓u go.string] : ¬ IsIntArgType go.string := by
  rintro (h | ⟨h, -⟩)
  · exact not_isIntType_string h
  · rw [go.is_underlying] at h; exact not_isIntType_string h

/-- A string type is not an integer type (`string` is its own underlying type). -/
theorem IsStrArgType.not_isIntArgType [go.string ↓u go.string] {t : go.GoType}
    (h : IsStrArgType t) : ¬ IsIntArgType t := by
  rcases h with rfl | ⟨hni, hu, -⟩
  · exact not_isIntArgType_string
  · rintro (h | ⟨h, -⟩)
    · exact hni h
    · rw [hu] at h; exact not_isIntType_string h

theorem StrArgValue.string (x : GoString) : StrArgValue (interface.mk go.string #x) x :=
  ⟨Or.inl rfl, rfl⟩

/-- An argument of a named type `t` whose underlying type is `string` and that has no formatting
method (`type UID string`) holds its string. -/
theorem StrArgValue.named (t : go.GoType) (x : GoString) (ht : ¬ IsIntType t)
    (hu : underlying t = go.string) (hm : NoFmtMethods t) :
    StrArgValue (interface.mk t #x) x :=
  ⟨Or.inr ⟨ht, hu, hm⟩, rfl⟩

theorem StrArgValue.uniq [go.IntoValInj GoString] {ii : GoInterfaceOk} {x y : GoString}
    (hx : StrArgValue ii x) (hy : StrArgValue ii y) : x = y :=
  go.intoVal_inj (hx.2.symm.trans hy.2)

theorem ArgsWf.nil : ArgsWf ([] : List GoInterface) := by
  intro ii h; simp at h

theorem ArgsWf.cons_string [go.string ↓u go.string] (x : GoString) (args : List GoInterface)
    (h : ArgsWf args) : ArgsWf (interface.mkOk go.string #x :: args) := by
  intro ii hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq
    exact ⟨fun _ => ⟨x, rfl⟩, fun hi => absurd hi not_isIntArgType_string, Or.inl (Or.inl rfl)⟩
  · exact h ii hmem

theorem ArgsWf.cons_int [go.string ↓u go.string] (ii : GoInterfaceOk) (z : Int)
    (args : List GoInterface) (hz : IntArgValue ii z) (h : ArgsWf args) :
    ArgsWf (interface.ok ii :: args) := by
  intro ii' hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq
    refine ⟨fun hs => ?_, fun _ => ⟨z, hz⟩, Or.inr (Or.inl hz.isIntArgType)⟩
    exfalso
    have := hz.isIntArgType
    rw [hs] at this
    exact not_isIntArgType_string this
  · exact h ii' hmem

/-- A named string type without formatting methods (`type UID string`) holding a string. -/
theorem ArgsWf.cons_named_string (t : go.GoType) (x : GoString) (args : List GoInterface)
    (hs : t ≠ go.string) (ht : ¬ IsIntType t) (hu : underlying t = go.string)
    (hm : NoFmtMethods t) (h : ArgsWf args) : ArgsWf (interface.mkOk t #x :: args) := by
  intro ii hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq
    refine ⟨fun h' => absurd h' hs, fun hi => ?_, Or.inr (Or.inr ⟨Or.inr ⟨ht, hu, hm⟩, x, rfl⟩)⟩
    exfalso
    rcases hi with hi | ⟨hi, -⟩
    · exact ht hi
    · rw [hu] at hi; exact not_isIntType_string hi
  · exact h ii hmem

theorem ArgsWf.cons_other (t : go.GoType) (v : val) (args : List GoInterface)
    (hs : t ≠ go.string) (hi : ¬ IsIntArgType t) (hb : IsBasicType t) (h : ArgsWf args) :
    ArgsWf (interface.mkOk t v :: args) := by
  intro ii hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq; exact ⟨fun h' => absurd h' hs, fun h' => absurd h' hi, Or.inl hb⟩
  · exact h ii hmem

theorem ArgsWf.cons_nil (args : List GoInterface) (h : ArgsWf args) :
    ArgsWf (interface.nil :: args) := by
  intro ii hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · cases heq
  · exact h ii hmem

theorem ArgsWf.stringArgsWf {args : List GoInterface} (h : ArgsWf args) : StringArgsWf args :=
  fun ii hmem hty => (h ii hmem).1 hty

/-! Inversions of `SprintfOut`, to compute the output of a given format. -/

theorem SprintfOut.done_inv {out : GoString} (h : SprintfOut [] [] out) : out = [] := by
  cases h
  rfl

theorem SprintfOut.byte_inv {c : w8} {f : GoString} {args : List GoInterface} {out : GoString}
    (hc : c ≠ W8 37) (h : SprintfOut (c :: f) args out) :
    ∃ out', out = c :: out' ∧ SprintfOut f args out' := by
  generalize hF : c :: f = F at h
  cases h with
  | done => cases hF
  | extra => cases hF
  | byte c' f' _ out' _ h' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨rfl, rfl⟩ := hF
    exact ⟨out', rfl, h'⟩
  | percent => simp only [List.cons.injEq] at hF; exact absurd hF.1 hc
  | str => simp only [List.cons.injEq] at hF; exact absurd hF.1 hc
  | strV => simp only [List.cons.injEq] at hF; exact absurd hF.1 hc
  | int => simp only [List.cons.injEq] at hF; exact absurd hF.1 hc
  | hex => simp only [List.cons.injEq] at hF; exact absurd hF.1 hc
  | other => simp only [List.cons.injEq] at hF; exact absurd hF.1 hc

/-- `%s` or `%v` of an interface holding the string `x` (`StrArgValue`) gives `x`. Under `%v`,
the argument must not be an integer argument as well (`IsStrArgType.not_isIntArgType`). -/
theorem SprintfOut.strArg_inv [go.IntoValInj GoString] {c : w8} {ii : GoInterfaceOk}
    {x f : GoString} {args : List GoInterface} {out : GoString}
    (hc : c = W8 115 ∨ c = W8 118) (hx : StrArgValue ii x)
    (hni : c = W8 118 → ¬ IsIntArgType ii.ty)
    (h : SprintfOut (W8 37 :: c :: f) (interface.ok ii :: args) out) :
    ∃ out', out = x ++ out' ∧ SprintfOut f args out' := by
  generalize hF : W8 37 :: c :: f = F at h
  generalize hA : interface.ok ii :: args = A at h
  cases h with
  | done => cases hF
  | extra => cases hF
  | byte _ _ _ _ hc' _ =>
    exact absurd (List.cons.inj hF).1.symm hc'
  | percent =>
    have h2 := (List.cons.inj (List.cons.inj hF).2).1
    rcases hc with rfl | rfl <;> exact absurd h2 (by decide)
  | str ii' y f' args' out' hy h' | strV ii' y f' args' out' hy h' =>
    obtain ⟨-, hF2⟩ := List.cons.inj hF
    obtain ⟨-, rfl⟩ := List.cons.inj hF2
    obtain ⟨hii, rfl⟩ := List.cons.inj hA
    cases hii
    rw [hx.uniq hy]
    exact ⟨out', rfl, h'⟩
  | int f'' rest' w' ii' z' args' out' hp hz h' =>
    obtain ⟨-, hf⟩ := List.cons.inj hF
    subst hf
    obtain ⟨hii, -⟩ := List.cons.inj hA
    cases hii
    rcases hc with rfl | rfl
    · simp [parseIntVerb] at hp
    · exact absurd hz.isIntArgType (hni rfl)
  | hex f'' rest' upper' w' ii' z' args' out' hp hz h' =>
    obtain ⟨-, hf⟩ := List.cons.inj hF
    subst hf
    obtain ⟨hii, -⟩ := List.cons.inj hA
    cases hii
    rcases hc with rfl | rfl
    · simp [parseHexVerb] at hp
    · exact absurd hz.isIntArgType (hni rfl)
  | other _ _ _ hnot =>
    obtain ⟨-, hf⟩ := List.cons.inj hF
    subst hf
    subst hA
    exact absurd (Or.inr (Or.inl ⟨hc, _, _, rfl, hx.1⟩)) hnot

theorem SprintfOut.str_inv [go.IntoValInj GoString] {x f : GoString} {args : List GoInterface}
    {out : GoString}
    (h : SprintfOut (W8 37 :: W8 115 :: f) (interface.mkOk go.string #x :: args) out) :
    ∃ out', out = x ++ out' ∧ SprintfOut f args out' :=
  SprintfOut.strArg_inv (.inl rfl) (StrArgValue.string x) (fun h => absurd h (by decide)) h

/-- `%v` of an interface holding the string `x` gives `x`, as `%s` does. -/
theorem SprintfOut.strV_inv [go.IntoValInj GoString] [go.string ↓u go.string] {x f : GoString}
    {args : List GoInterface} {out : GoString}
    (h : SprintfOut (W8 37 :: W8 118 :: f) (interface.mkOk go.string #x :: args) out) :
    ∃ out', out = x ++ out' ∧ SprintfOut f args out' :=
  SprintfOut.strArg_inv (.inr rfl) (StrArgValue.string x)
    (fun _ => not_isIntArgType_string) h

/-- `Sprintf("%s" + f, x, ...)` begins with `x`. -/
theorem SprintfOut.str_prefix [go.IntoValInj GoString] (x f : GoString)
    (args : List GoInterface) (out : GoString)
    (h : SprintfOut (go!"%s" ++ f) (interface.mkOk go.string #x :: args) out) : x <+: out := by
  have hfmt : go!"%s" ++ f = W8 37 :: W8 115 :: f := rfl
  rw [hfmt] at h
  obtain ⟨out', rfl, -⟩ := SprintfOut.str_inv h
  exact ⟨out', rfl⟩

/-- `Sprintf("%s%x", x, n)` begins with `x` (whatever the second argument). -/
theorem SprintfOut.str_x_prefix [go.IntoValInj GoString] (x : GoString)
    (args : List GoInterface) (out : GoString)
    (h : SprintfOut go!"%s%x" (interface.mkOk go.string #x :: args) out) : x <+: out :=
  SprintfOut.str_prefix x go!"%x" args out h

theorem SprintfOut.int_inv [go.string ↓u go.string] {f rest : GoString} {w : Nat} {ii : GoInterfaceOk} {z : Int}
    {args : List GoInterface} {out : GoString}
    (hp : parseIntVerb f = some (w, rest)) (hz : IntArgValue ii z)
    (huniq : ∀ z', IntArgValue ii z' → z' = z)
    (h : SprintfOut (W8 37 :: f) (interface.ok ii :: args) out) :
    ∃ out', out = decimalPad w z ++ out' ∧ SprintfOut rest args out' := by
  generalize hF : W8 37 :: f = F at h
  generalize hA : interface.ok ii :: args = A at h
  cases h with
  | done => cases hF
  | extra => cases hF
  | byte _ _ _ _ hc _ =>
    simp only [List.cons.injEq] at hF
    exact absurd hF.1.symm hc
  | percent f' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    simp [parseIntVerb] at hp
  | str ii' y f' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    simp [parseIntVerb] at hp
  | strV ii' y f' args' out' hy =>
    obtain ⟨hii, -⟩ := List.cons.inj hA
    cases hii
    exact absurd hz.isIntArgType hy.1.not_isIntArgType
  | int f' rest' w' ii' z' args' out' hp' hz' h' =>
    simp only [List.cons.injEq] at hF hA
    obtain ⟨-, rfl⟩ := hF
    obtain ⟨hii, rfl⟩ := hA
    cases hii
    rw [hp] at hp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    rw [huniq z' hz']
    exact ⟨out', rfl, h'⟩
  | hex f' rest' upper' w' ii' z' args' out' hp' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    rw [parseHexVerb_none_of_parseIntVerb hp] at hp'
    cases hp'
  | other _ _ _ hnot =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    subst hA
    refine absurd ?_ hnot
    cases f with
    | nil => simp [parseIntVerb] at hp
    | cons c f =>
      exact Or.inr (Or.inr (Or.inl ⟨by rw [hp]; rfl, _, _, rfl, hz.isIntArgType⟩))

/-- A hexadecimal directive (`parseHexVerb`: `%x`, `%X`, `%0Nx`, `%0NX`) of an interface holding
the integer `z` gives `widthPad 16 upper w z`, and consumes the argument. -/
theorem SprintfOut.hexW_inv {f rest : GoString} {upper : Bool} {w : Nat} {ii : GoInterfaceOk}
    {z : Int} {args : List GoInterface} {out : GoString}
    (hp : parseHexVerb f = some (upper, w, rest)) (hz : IntArgValue ii z)
    (huniq : ∀ z', IntArgValue ii z' → z' = z)
    (h : SprintfOut (W8 37 :: f) (interface.ok ii :: args) out) :
    ∃ out', out = widthPad 16 upper w z ++ out' ∧ SprintfOut rest args out' := by
  generalize hF : W8 37 :: f = F at h
  generalize hA : interface.ok ii :: args = A at h
  cases h with
  | done => cases hF
  | extra => cases hF
  | byte _ _ _ _ hc _ =>
    simp only [List.cons.injEq] at hF
    exact absurd hF.1.symm hc
  | percent f' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    simp [parseHexVerb] at hp
  | str ii' y f' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    simp [parseHexVerb] at hp
  | strV ii' y f' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    simp [parseHexVerb] at hp
  | int f' rest' w' ii' z' args' out' hp' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    rw [parseHexVerb_none_of_parseIntVerb hp'] at hp
    cases hp
  | hex f' rest' upper' w' ii' z' args' out' hp' hz' h' =>
    simp only [List.cons.injEq] at hF hA
    obtain ⟨-, rfl⟩ := hF
    obtain ⟨hii, rfl⟩ := hA
    cases hii
    rw [hp] at hp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    obtain ⟨rfl, rfl, rfl⟩ := hp'
    rw [huniq z' hz']
    exact ⟨out', rfl, h'⟩
  | other _ _ _ hnot =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    subst hA
    refine absurd ?_ hnot
    cases f with
    | nil => simp [parseHexVerb] at hp
    | cons c f =>
      exact Or.inr (Or.inr (Or.inr ⟨by rw [hp]; rfl, _, _, rfl, hz.isIntArgType⟩))

/-- `%x` of an interface holding the integer `z` gives `hexadecimal z`. -/
theorem SprintfOut.hex_inv {f : GoString} {ii : GoInterfaceOk} {z : Int}
    {args : List GoInterface} {out : GoString}
    (hz : IntArgValue ii z) (huniq : ∀ z', IntArgValue ii z' → z' = z)
    (h : SprintfOut (W8 37 :: W8 120 :: f) (interface.ok ii :: args) out) :
    ∃ out', out = hexadecimal z ++ out' ∧ SprintfOut f args out' := by
  have hp : parseHexVerb (W8 120 :: f) = some (false, 0, f) := by simp [parseHexVerb]
  rw [← widthPad_hex_false_zero]
  exact SprintfOut.hexW_inv hp hz huniq h

/-- `%%` gives `%`. -/
theorem SprintfOut.percent_inv {f : GoString} {args : List GoInterface} {out : GoString}
    (h : SprintfOut (W8 37 :: W8 37 :: f) args out) :
    ∃ out', out = W8 37 :: out' ∧ SprintfOut f args out' := by
  generalize hF : W8 37 :: W8 37 :: f = F at h
  cases h with
  | done => cases hF
  | extra => cases hF
  | byte _ _ _ _ hc _ =>
    simp only [List.cons.injEq] at hF
    exact absurd hF.1.symm hc
  | percent f' args' out' h' =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, -, rfl⟩ := hF
    exact ⟨out', rfl, h'⟩
  | str =>
    simp only [List.cons.injEq] at hF
    exact absurd hF.2.1 (by decide)
  | strV =>
    simp only [List.cons.injEq] at hF
    exact absurd hF.2.1 (by decide)
  | int f' _ _ _ _ _ _ hp =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    simp [parseIntVerb] at hp
  | hex f' _ _ _ _ _ _ _ hp =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    simp [parseHexVerb] at hp
  | other _ _ _ hnot =>
    simp only [List.cons.injEq] at hF
    obtain ⟨-, rfl⟩ := hF
    exact absurd (Or.inl rfl) hnot

/-- The integer an `IntArgValue` holds has magnitude below `2^64`. -/
theorem IntArgValue.natAbs_lt {ii : GoInterfaceOk} {z : Int} (h : IntArgValue ii z) :
    z.natAbs < 2 ^ 64 := by
  induction h with
  | named _ _ _ _ _ _ _ ih => exact ih
  | _ => word

theorem IntArgValue.uniq_int64 [go.IntoValInj w64] (n : w64) :
    ∀ z', IntArgValue (interface.mk go.int64 #n) z' → z' = sint.Z n := by
  intro z' h
  obtain ⟨n', hv, rfl⟩ := IntArgValue.of_int64 h
  rw [go.intoVal_inj hv]

theorem IntArgValue.uniq_int [go.IntoValInj w64] (n : w64) :
    ∀ z', IntArgValue (interface.mk go.int #n) z' → z' = sint.Z n := by
  intro z' h
  obtain ⟨n', hv, rfl⟩ := IntArgValue.of_int h
  rw [go.intoVal_inj hv]

theorem IntArgValue.uniq_uint64 [go.IntoValInj w64] (n : w64) :
    ∀ z', IntArgValue (interface.mk go.uint64 #n) z' → z' = uint.Z n := by
  intro z' h
  obtain ⟨n', hv, rfl⟩ := IntArgValue.of_uint64 h
  rw [go.intoVal_inj hv]

theorem IntArgValue.uniq_uint16 [go.IntoValInj w16] (n : w16) :
    ∀ z', IntArgValue (interface.mk go.uint16 #n) z' → z' = uint.Z n := by
  intro z' h
  obtain ⟨n', hv, rfl⟩ := IntArgValue.of_uint16 h
  rw [go.intoVal_inj hv]

/-- `Sprintf("%s/%v", x, n)` for a string `x` and an `int64` `n` is exactly `x/n`, `n` in decimal. -/
theorem SprintfOut.str_slash_v_int64 [go.IntoValInj GoString] [go.IntoValInj w64] [go.string ↓u go.string]
    (x : GoString) (n : w64) (out : GoString)
    (h : SprintfOut go!"%s/%v" [interface.mkOk go.string #x, interface.mkOk go.int64 #n] out) :
    out = x ++ go!"/" ++ decimal (sint.Z n) := by
  have hfmt : go!"%s/%v" = W8 37 :: W8 115 :: W8 47 :: W8 37 :: [W8 118] := rfl
  rw [hfmt] at h
  obtain ⟨o1, rfl, h1⟩ := SprintfOut.str_inv h
  obtain ⟨o2, rfl, h2⟩ := SprintfOut.byte_inv (by decide) h1
  obtain ⟨o3, rfl, h3⟩ := SprintfOut.int_inv (w := 0) (rest := []) (by decide) (IntArgValue.int64 n)
    (IntArgValue.uniq_int64 n) h2
  rw [SprintfOut.done_inv h3, decimalPad_zero]
  simp

/-- `Sprintf("%s%05d", x, n)` for a string `x` and a `uint16` `n` is exactly `x` then `n` in
decimal with leading zeros up to 5 digits. -/
theorem SprintfOut.str_05d_uint16 [go.IntoValInj GoString] [go.IntoValInj w16] [go.string ↓u go.string]
    (x : GoString) (n : w16) (out : GoString)
    (h : SprintfOut go!"%s%05d" [interface.mkOk go.string #x, interface.mkOk go.uint16 #n] out) :
    out = x ++ padZeros 5 (decimal (uint.Z n)) := by
  have hfmt : go!"%s%05d" = W8 37 :: W8 115 :: W8 37 :: [W8 48, W8 53, W8 100] := rfl
  rw [hfmt] at h
  obtain ⟨o1, rfl, h1⟩ := SprintfOut.str_inv h
  obtain ⟨o2, rfl, h2⟩ := SprintfOut.int_inv (w := 5) (rest := []) (by decide) (IntArgValue.uint16 n)
    (IntArgValue.uniq_uint16 n) h1
  rw [SprintfOut.done_inv h2, decimalPad_of_nonneg _ (by word)]
  simp

theorem IntArgValue.uniq_uint8 [go.IntoValInj w8] (n : w8) :
    ∀ z', IntArgValue (interface.mk go.uint8 #n) z' → z' = uint.Z n := by
  intro z' h
  obtain ⟨n', hv, rfl⟩ := IntArgValue.of_uint8 h
  rw [go.intoVal_inj hv]

/-- `Sprintf("%%%02X", b)` for a byte `b` (a percent-encoded byte) is exactly `%` then the two
upper-case hexadecimal digits of `b`. -/
theorem SprintfOut.pct_02X_uint8 [go.IntoValInj w8] (b : w8) (out : GoString)
    (h : SprintfOut go!"%%%02X" [interface.mkOk go.uint8 #b] out) :
    out = W8 37 :: bytesHex true [b] := by
  have hfmt : go!"%%%02X" = W8 37 :: W8 37 :: W8 37 :: [W8 48, W8 50, W8 88] := rfl
  rw [hfmt] at h
  obtain ⟨o1, rfl, h1⟩ := SprintfOut.percent_inv h
  obtain ⟨o2, rfl, h2⟩ := SprintfOut.hexW_inv (upper := true) (w := 2) (rest := []) (by decide)
    (IntArgValue.uint8 b) (IntArgValue.uniq_uint8 b) h1
  rw [SprintfOut.done_inv h2, widthPad_hex_two_byte, List.append_nil]

/-- `Sprintf("%s/%016d", x, n)` for a string `x` and a non-negative `int` `n` is exactly `x/` then
`n` in decimal with leading zeros up to 16 digits. -/
theorem SprintfOut.str_slash_016d_int [go.IntoValInj GoString] [go.IntoValInj w64] [go.string ↓u go.string]
    (x : GoString) (n : w64) (hn : 0 ≤ sint.Z n) (out : GoString)
    (h : SprintfOut go!"%s/%016d" [interface.mkOk go.string #x, interface.mkOk go.int #n] out) :
    out = x ++ go!"/" ++ padZeros 16 (decimal (sint.Z n)) := by
  have hfmt : go!"%s/%016d" =
      W8 37 :: W8 115 :: W8 47 :: W8 37 :: [W8 48, W8 49, W8 54, W8 100] := rfl
  rw [hfmt] at h
  obtain ⟨o1, rfl, h1⟩ := SprintfOut.str_inv h
  obtain ⟨o2, rfl, h2⟩ := SprintfOut.byte_inv (by decide) h1
  obtain ⟨o3, rfl, h3⟩ := SprintfOut.int_inv (w := 16) (rest := []) (by decide) (IntArgValue.int n)
    (IntArgValue.uniq_int n) h2
  rw [SprintfOut.done_inv h3, decimalPad_of_nonneg _ hn]
  simp

/-- `Sprintf("%v", x)` for a string `x` is exactly `x`. -/
theorem SprintfOut.v_string [go.IntoValInj GoString] [go.string ↓u go.string] (x : GoString)
    (out : GoString) (h : SprintfOut go!"%v" [interface.mkOk go.string #x] out) : out = x := by
  have hfmt : go!"%v" = W8 37 :: [W8 118] := rfl
  rw [hfmt] at h
  obtain ⟨o1, rfl, h1⟩ := SprintfOut.strV_inv h
  rw [SprintfOut.done_inv h1]
  simp

/-- `Sprintf("%v", u)` for an argument `u` holding the string `x` (a `string`, or a named string
type without formatting methods, `StrArgValue.named`) is exactly `x`. -/
theorem SprintfOut.v_str [go.IntoValInj GoString] [go.string ↓u go.string] {ii : GoInterfaceOk}
    {x : GoString} (hx : StrArgValue ii x) (out : GoString)
    (h : SprintfOut go!"%v" [interface.ok ii] out) : out = x := by
  have hfmt : go!"%v" = W8 37 :: [W8 118] := rfl
  rw [hfmt] at h
  obtain ⟨o1, rfl, h1⟩ := SprintfOut.strArg_inv (.inr rfl) hx (fun _ => hx.1.not_isIntArgType) h
  rw [SprintfOut.done_inv h1]
  simp

/-! Named integer types. -/

/-- A type with an empty method set has no formatting method. -/
theorem NoFmtMethods.of_methodSetIs_nil (t : go.GoType) [go.MethodSetIs t []] : NoFmtMethods t := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact go.method_set_is (ms := []) _

/-- The value of an integer argument, read at its underlying type (given that each of Go's ten
integer types is its own underlying type, as the semantics says). -/
theorem IntArgValue.underlying_inv {ii : GoInterfaceOk} {z : Int} (h : IntArgValue ii z)
    (hu : ∀ u, IsIntType u → underlying u = u) :
    IntArgValue (interface.mk (underlying ii.ty) ii.v) z := by
  have h0 := h
  cases h with
  | named t v z _ _ _ h' => exact h'
  | _ => dsimp only at h0 ⊢; rw [hu _ (by simp [IsIntType])]; exact h0

/-- An argument of a named type `t` whose underlying type is `int64` and that has no formatting
method holds its `int64`. -/
theorem IntArgValue.named_int64 (t : go.GoType) (n : w64) (ht : ¬ IsIntType t)
    (hu : underlying t = go.int64) (hm : NoFmtMethods t) :
    IntArgValue (interface.mk t #n) (sint.Z n) :=
  .named t #n _ ht (by rw [hu]; simp [IsIntType]) hm (by rw [hu]; exact .int64 n)

theorem IntArgValue.uniq_named_int64 [go.IntoValInj w64] (t : go.GoType) (n : w64)
    (ht : ¬ IsIntType t) (hu : underlying t = go.int64) :
    ∀ z', IntArgValue (interface.mk t #n) z' → z' = sint.Z n := by
  intro z' h
  generalize hii : interface.mk t #n = ii at h
  cases h with
  | named t' v z'' _ _ _ h' =>
    simp only [GoInterfaceOk.mk.injEq] at hii
    obtain ⟨rfl, rfl⟩ := hii
    rw [hu] at h'
    obtain ⟨n', hv, rfl⟩ := IntArgValue.of_int64 h'
    rw [go.intoVal_inj hv]
  | _ =>
    simp only [GoInterfaceOk.mk.injEq] at hii
    exact absurd (by rw [hii.1]; simp [IsIntType]) ht

/-- The hexadecimal of an integer argument has at most 17 bytes (16 digits and a sign). -/
theorem IntArgValue.length_hexadecimal_le {ii : GoInterfaceOk} {z : Int} (h : IntArgValue ii z) :
    (hexadecimal z).length ≤ 17 :=
  fmt.length_hexadecimal_le z h.natAbs_lt

/-- `Sprintf("%s%x", x, n)` for a string `x` and an argument `n` holding the integer `z` is
exactly `x` then the hexadecimal of `z`. -/
theorem SprintfOut.str_x [go.IntoValInj GoString] (x : GoString) {ii : GoInterfaceOk} {z : Int}
    (hz : IntArgValue ii z) (huniq : ∀ z', IntArgValue ii z' → z' = z) (out : GoString)
    (h : SprintfOut go!"%s%x" [interface.mkOk go.string #x, interface.ok ii] out) :
    out = x ++ hexadecimal z := by
  have hfmt : go!"%s%x" = W8 37 :: W8 115 :: W8 37 :: [W8 120] := rfl
  rw [hfmt] at h
  obtain ⟨o1, rfl, h1⟩ := SprintfOut.str_inv h
  obtain ⟨o2, rfl, h2⟩ := SprintfOut.hex_inv hz huniq h1
  rw [SprintfOut.done_inv h2]
  simp

/-- `Sprintf("%s%x", x, n)` for a string `x` and an `int64` `n` is exactly `x` then `n` in
lowercase hexadecimal, at most `x.length + 17` bytes. -/
theorem SprintfOut.str_x_int64 [go.IntoValInj GoString] [go.IntoValInj w64]
    (x : GoString) (n : w64) (out : GoString)
    (h : SprintfOut go!"%s%x" [interface.mkOk go.string #x, interface.mkOk go.int64 #n] out) :
    out = x ++ hexadecimal (sint.Z n) ∧ out.length ≤ x.length + 17 := by
  have hout := SprintfOut.str_x x (IntArgValue.int64 n) (IntArgValue.uniq_int64 n) out h
  refine ⟨hout, ?_⟩
  rw [hout, List.length_append]
  have := (IntArgValue.int64 n).length_hexadecimal_le
  omega

/-- `Sprintf("%s%x", x, n)` for a string `x` and an `n` of a named type `t` whose underlying type
is `int64` and that has no formatting method (`type LeaseID int64`) is exactly `x` then `n` in
lowercase hexadecimal, at most `x.length + 17` bytes. -/
theorem SprintfOut.str_x_named_int64 [go.IntoValInj GoString] [go.IntoValInj w64]
    (x : GoString) (t : go.GoType) (n : w64) (ht : ¬ IsIntType t) (hu : underlying t = go.int64)
    (hm : NoFmtMethods t) (out : GoString)
    (h : SprintfOut go!"%s%x" [interface.mkOk go.string #x, interface.mkOk t #n] out) :
    out = x ++ hexadecimal (sint.Z n) ∧ out.length ≤ x.length + 17 := by
  have hz := IntArgValue.named_int64 t n ht hu hm
  have hout := SprintfOut.str_x x hz (IntArgValue.uniq_named_int64 t n ht hu) out h
  refine ⟨hout, ?_⟩
  rw [hout, List.length_append]
  have := hz.length_hexadecimal_le
  omega

/-! Tests of `SprintfOut`, `ArgsWf` and the decimals. -/

example (pfx : GoString) (n : w64) :
    StringArgsWf [interface.mkOk go.string #pfx, interface.mkOk go.int64 #n] :=
  .cons_string _ _ (.cons_other _ _ _ (by simp [go.int64, go.string]) .nil)

example [go.string ↓u go.string] (pfx : GoString) (n : w64) :
    ArgsWf [interface.mkOk go.string #pfx, interface.mkOk go.int64 #n] :=
  .cons_string _ _ (.cons_int _ _ _ (.int64 n) .nil)

example : decimal (-42) = go!"-42" := by simp [decimal, decimalNat_eq, digitByte]
example : decimalPad 5 (-42) = go!"-0042" := by
  simp [decimalPad, padZeros, decimalNat_eq, digitByte]
example : decimalPad 2 12345 = go!"12345" := by
  simp [decimalPad, padZeros, decimalNat_eq, digitByte]

end prefix_lemmas

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : fmt.Assumptions]

/-- What the pool `ppFree` holds (and its `New` returns): an `any` holding a `*pp` at `l`, with the
printer's struct, its buffer `buf` and `wrappedErrs` empty, and their backing arrays' capacity
(`pp.free` empties them; `newPrinter` relies on that and does not). -/
def ppFreeElem (x : GoAny) : IProp GF :=
  iprop(∃ (l : Loc) (v : pp),
    ⌜x = interface.mkOk (go.GoType.PointerType pp.ty) #l⌝ ∗ l ↦ v ∗
    v.buf' ↦* ([] : List w8) ∗ ownSliceCap w8 v.buf' (DFrac.own 1) ∗
    v.wrappedErrs' ↦* ([] : List w64) ∗ ownSliceCap w64 v.wrappedErrs' (DFrac.own 1))

/-- The package-initialized state: `ppFree` is a `sync.Pool` of printers (`ppFreeElem`), whose
`New` is not `nil` and needs nothing. -/
def isInit : IProp GF :=
  iprop(∃ f : GoFunc, ⌜f ≠ func.nil⌝ ∗ sync.isPool (globalAddr ppFree) f iprop(True) ppFreeElem)

instance isInit_persistent : Persistent (isInit (GF := GF)) := by
  unfold isInit; infer_instance

instance isPkgInit_inst : IsPkgInit (IProp GF) pkg_id.fmt :=
  define_is_pkg_init isInit
instance get_isPkgInit_wf_inst : GetIsPkgInitWf (IProp GF) pkg_id.fmt :=
  build_get_is_pkg_init_wf
end wps

end fmt

end Perennial
