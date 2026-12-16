/-
The top-word transformations in nat.bitLen preserve the bit length. Each
additional low word contributes exactly 64 bits to a nonzero magnitude.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

namespace Perennial.math.big

abbrev fillTop (x : w64) : w64 :=
  let a := x ||| (x >>> W64 1)
  let b := a ||| (a >>> W64 2)
  let c := b ||| (b >>> W64 4)
  let d := c ||| (c >>> W64 8)
  let e := d ||| (d >>> W64 16)
  e ||| ((e >>> W64 16) >>> W64 16)

private theorem or_bound (x y : w64) (k : Nat) (h : y.toNat ≤ x.toNat) :
    (x ||| y).toNat < 2 ^ k ↔ x.toNat < 2 ^ k := by
  rw [BitVec.toNat_or]
  exact ⟨fun ht => Nat.lt_of_le_of_lt Nat.left_le_or ht,
    fun ht => Nat.or_lt_two_pow ht (Nat.lt_of_le_of_lt h ht)⟩

private theorem shr_le (x n : w64) : (x >>> n).toNat ≤ x.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  exact Nat.shiftRight_le _ _

theorem fillTop_bound (x : w64) (k : Nat) :
    uint.Z (fillTop x) < 2 ^ k ↔ uint.Z x < 2 ^ k := by
  change ((fillTop x).toNat : Int) < 2 ^ k ↔ (x.toNat : Int) < 2 ^ k
  norm_cast
  unfold fillTop
  dsimp only
  rw [or_bound _ _ _ (Nat.le_trans (shr_le _ _) (shr_le _ _))]
  repeat rw [or_bound _ _ _ (shr_le _ _)]

theorem top_length (x : w64) (hx : x ≠ W64 0) (k : Nat)
    (h1 : uint.Z (fillTop x) < 2 ^ k)
    (h2 : fillTop x = 0 ∨ 2 ^ k ≤ 2 * uint.Z (fillTop x)) :
    uint.Z x < 2 ^ k ∧ 2 ^ k ≤ 2 * uint.Z x := by
  have hp : 0 < uint.Z x := by word
  refine ⟨(fillTop_bound x k).mp h1, ?_⟩
  have hne : fillTop x ≠ 0 := by
    intro h
    have := (fillTop_bound x 0).mp (by rw [h]; decide)
    omega
  have h := h2.resolve_left hne
  cases k with
  | zero => simp; omega
  | succ k =>
    rw [Int.pow_succ] at h ⊢
    have := mt (fillTop_bound x k).mpr (by omega)
    omega

theorem magnitude_length (ws : List w64) (x : w64) (k : Nat)
    (h : uint.Z x < 2 ^ k ∧ 2 ^ k ≤ 2 * uint.Z x) :
    natValue (ws ++ [x]) < 2 ^ (ws.length * 64 + k) ∧
    2 ^ (ws.length * 64 + k) ≤ 2 * natValue (ws ++ [x]) := by
  induction ws with
  | nil => simpa [natValue] using h
  | cons a ws ih =>
    have ha : 0 ≤ uint.Z a ∧ uint.Z a < 2 ^ 64 := by constructor <;> word
    rw [List.length_cons, show (ws.length + 1) * 64 + k = 64 + (ws.length * 64 + k) by omega,
      Int.pow_add, List.cons_append, natValue]
    omega

theorem bit_length_log (x : Int) (k : Nat) (hx : 0 < x)
    (h : x < 2 ^ k ∧ 2 ^ k ≤ 2 * x) : x.toNat.log2 + 1 = k := by
  cases k with
  | zero => simp at h; omega
  | succ k =>
    have hu : x.toNat < 2 ^ (k + 1) := by
      have he := h.1
      rw [← Int.toNat_of_nonneg (Int.le_of_lt hx)] at he
      exact_mod_cast he
    have hl : 2 ^ k ≤ x.toNat := by
      rw [Int.pow_succ] at h
      have he : (2 : Int) ^ k ≤ (x.toNat : Int) := by omega
      exact_mod_cast he
    exact congrArg Nat.succ ((Nat.log2_eq_iff (by omega)).mpr ⟨hl, hu⟩)

end Perennial.math.big
