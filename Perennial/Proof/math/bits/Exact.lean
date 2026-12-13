/-
The `len8tab` table of `math/bits` and the arithmetic of `Len64`: the facts of the proof of
`Len64`'s spec (`Len64.lean`).
-/
module

public import Perennial.Proof.math.bits.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace math.bits

set_option maxRecDepth 100000 in
theorem len8tab_eq [GooseExts] [go_gctx : GoGlobalContext] : ∃ s : GoString, len8tab = #s ∧ s.length = 256 :=
  ⟨_, rfl, rfl⟩

/-- bit length of a byte -/
def blen8 (i : Nat) : Nat :=
  if i < 1 then 0 else if i < 2 then 1 else if i < 4 then 2 else if i < 8 then 3 else
  if i < 16 then 4 else if i < 32 then 5 else if i < 64 then 6 else if i < 128 then 7 else 8

theorem len8tab_lookup {s : GoString} (h : s = (List.range 256).map (fun i => W8 (blen8 i))) :
    ∀ i < 256, s[i]? = some (W8 (blen8 i)) := by
  intro i hi; subst h; simp [hi]

-- (one list comparison instead of 256 lookups)
set_option maxRecDepth 10000 in
theorem len8tab_exact [GooseExts] [GoGlobalContext] :
    ∃ s : GoString, len8tab = #s ∧ s.length = 256 ∧
      ∀ i < 256, s[i]? = some (W8 (blen8 i)) :=
  ⟨_, rfl, rfl, len8tab_lookup (by decide)⟩

set_option maxRecDepth 10000 in
theorem blen8_spec (i : Nat) (h : i < 256) :
    i < 2 ^ blen8 i ∧ (i = 0 ∨ 2 ^ blen8 i ≤ 2 * i) ∧ blen8 i ≤ 8 := by
  revert i; decide

theorem len_fin (x l : w64) (n i : Nat) (hi : i = uint.nat x / 2 ^ n) (hi256 : i < 256)
    (hn : n ≤ 56) (hpos : n = 0 ∨ 2 ^ n ≤ uint.nat x) (hl : uint.nat l = n + blen8 i) :
    uint.Z l ≤ 64 ∧ uint.Z x < 2 ^ uint.nat l ∧ (x = 0 ∨ 2 ^ uint.nat l ≤ 2 * uint.Z x) := by
  obtain ⟨h1, h2, h3⟩ := blen8_spec i hi256
  have hN : 0 < 2 ^ n := Nat.two_pow_pos n
  have hxl : uint.nat x < 2 ^ n * 2 ^ blen8 i := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul hN).1 (hi ▸ h1)
  have hdm : i * 2 ^ n ≤ uint.nat x := hi ▸ Nat.div_mul_le_self _ _
  have hzx : uint.Z x = (uint.nat x : Int) := by word
  refine ⟨?_, ?_, ?_⟩
  · have : uint.Z l = (uint.nat l : Int) := by word
    omega
  · have : (2 : Int) ^ (n + blen8 i) = ((2 ^ n * 2 ^ blen8 i : Nat) : Int) := by
      rw [← Nat.pow_add]; norm_cast
    rw [hl, this, hzx]; exact_mod_cast hxl
  · rcases h2 with h2 | h2
    · left
      subst h2
      rcases hpos with hpos | hpos
      · subst hpos; simp at hi; word
      · have := Nat.div_pos hpos hN; omega
    · right
      have e : (2 : Int) ^ (n + blen8 i) = ((2 ^ n * 2 ^ blen8 i : Nat) : Int) := by
        rw [← Nat.pow_add]; norm_cast
      rw [hl, e, hzx]
      have : 2 ^ n * 2 ^ blen8 i ≤ 2 * uint.nat x := by
        calc 2 ^ n * 2 ^ blen8 i ≤ 2 ^ n * (2 * i) := Nat.mul_le_mul_left _ h2
          _ = 2 * (i * 2 ^ n) := by rw [Nat.mul_comm i, Nat.mul_left_comm]
          _ ≤ 2 * uint.nat x := Nat.mul_le_mul_left _ hdm
      exact_mod_cast this

theorem len_fin' (x l : w64) (b : w8) (n i : Nat) (heq : W8 (blen8 i) = b)
    (hl : uint.nat l = n + uint.nat b) (hn : n ≤ 56) (hi : i = uint.nat x / 2 ^ n)
    (hi256 : i < 256) (hpos : n = 0 ∨ 2 ^ n ≤ uint.nat x) :
    uint.Z l ≤ 64 ∧ uint.Z x < 2 ^ uint.nat l ∧ (x = 0 ∨ 2 ^ uint.nat l ≤ 2 * uint.Z x) ∧
      (x = 0 → l = 0) := by
  have := (blen8_spec i hi256).2.2
  have hl' : uint.nat l = n + blen8 i := by rw [hl, ← heq]; word
  obtain ⟨h1, h2, h3⟩ := len_fin x l n i hi hi256 hn hpos hl'
  refine ⟨h1, h2, h3, fun hx => ?_⟩
  subst hx
  have hx0 : uint.nat (0 : w64) = 0 := by word
  have hn0 : n = 0 := by
    rcases hpos with h | h
    · exact h
    · rw [hx0] at h; exact absurd h (Nat.not_le.2 (Nat.two_pow_pos n))
  subst hn0
  have hi0 : i = 0 := by rw [hi, hx0]
  subst hi0
  have hb0 : blen8 0 = 0 := by decide
  rw [hb0] at hl'
  word

/-- The state of `Len64` after shifting `x` (initially `X`) right by `n` bits: `x < 2 ^ b`. -/
def LenInv (X b : Nat) (x n : w64) : Prop :=
  uint.nat x = X / 2 ^ uint.nat n ∧ uint.nat x < 2 ^ b ∧ uint.nat n + b ≤ 64 ∧
    (uint.nat n = 0 ∨ 2 ^ uint.nat n ≤ X)

theorem lenInv_init (X : Nat) (x : w64) (hX : uint.nat x = X) :
    LenInv X 64 x (zero_val w64) := by
  have := x.isLt
  simp only [LenInv, zero_val, ZeroVal.zeroValDef]
  refine ⟨?_, ?_, ?_, Or.inl ?_⟩ <;> simp [uint.nat] at * <;> omega

theorem lenInv_yes (X s : Nat) (x n x' n' : w64) (h : LenInv X (2 * s) x n)
    (hge : 2 ^ s ≤ uint.nat x) (hx' : uint.nat x' = uint.nat x / 2 ^ s)
    (hn' : uint.nat n' = uint.nat n + s) : LenInv X s x' n' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, by omega, Or.inr ?_⟩
  · rw [hx', hn', h1, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  · rw [hx', Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add,
      show s + s = 2 * s by omega]
    exact h2
  · rw [hn', Nat.pow_add, Nat.mul_comm]
    rw [h1] at hge
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).1 hge

theorem lenInv_no (X s : Nat) (x n : w64) (h : LenInv X (2 * s) x n)
    (hlt : uint.nat x < 2 ^ s) : LenInv X s x n :=
  ⟨h.1, hlt, by have := h.2.2.1; omega, h.2.2.2⟩

end math.bits

end Perennial
