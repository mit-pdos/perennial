/-
The byte encoder writes low bytes from right to left. The logical count
can exceed the destination length when the high word has zero padding.
-/
module

public import Perennial.Proof.math.big.Bytes
public import Perennial.Proof.math.big.Carry

@[expose] public section

namespace Perennial.math.big

theorem byteValue_zero (n : Nat) : byteValue (List.replicate n (W8 0)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, byteValue]; exact ih

theorem byteValue_cons (b : w8) (bs : List w8) :
    byteValue (b :: bs) = 256 ^ bs.length * uint.Z b + byteValue bs := by
  have hb : byteValue [b] = uint.Z b := by simp [byteValue]
  simpa only [List.singleton_append, hb] using byteValue_append [b] bs

theorem byteValue_nonneg (bs : List w8) : 0 ≤ byteValue bs := by
  induction bs with
  | nil => exact Int.le_refl _
  | cons b bs ih =>
    rw [byteValue_cons]
    exact Int.add_nonneg (Int.mul_nonneg (Int.pow_nonneg (by decide)) (by word)) ih

theorem byteValue_store (bs : List w8) (i : Nat) (b : w8) (hi : i < bs.length)
    (hz : bs[i]? = some (W8 0)) :
    byteValue (bs.set i b) = byteValue bs + 256 ^ (bs.length - (i + 1)) * uint.Z b := by
  have h := byteValue_append (bs.take i) (bs.drop i)
  rw [List.take_append_drop, List.drop_eq_getElem_cons hi, byteValue_cons] at h
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hz
  rw [hz, show uint.Z (W8 0) = 0 from rfl, Int.mul_zero, Int.zero_add] at h
  rw [List.set_eq_take_append_cons_drop, ite_eq_left hi, byteValue_append, byteValue_cons,
    h, List.length_cons, List.length_cons, List.length_drop]
  omega

theorem fits_words (ws : List w64) : natValue ws < 256 ^ (8 * ws.length) := by
  rw [Int.pow_mul]
  exact natValue_lt_radix ws

/-- The low k bytes have been emitted. The rest of the buffer is zero.
v is the part of the value still to be written. -/
def encodingState (n : Nat) (x : Int) (k : Nat) (v : Int) (bs : List w8) : Prop :=
  bs.length = n ∧ (∀ i, i + k < n → bs[i]? = some (W8 0)) ∧
  byteValue bs + 256 ^ k * v = x

theorem encoding_start (n : Nat) (x : Int) :
    encodingState n x 0 x (List.replicate n (W8 0)) := by
  refine ⟨List.length_replicate, ?_, ?_⟩
  · intro i hi
    rw [List.getElem?_replicate, ite_eq_left (by omega)]
  rw [byteValue_zero]; simp

theorem encoding_write {n k : Nat} {x v : Int} {bs : List w8} (i : Nat) (b : w8)
    (h : encodingState n x k (uint.Z b + 256 * v) bs) (hi : i + k + 1 = n) :
    encodingState n x (k + 1) v (bs.set i b) := by
  obtain ⟨hl, hz, he⟩ := h
  refine ⟨by simp [hl], ?_, ?_⟩
  · intro j hj
    rw [List.getElem?_set_ne (by omega), hz _ (by omega)]
  rw [byteValue_store _ _ _ (by omega) (hz _ (by omega)), show bs.length - (i + 1) = k by omega,
    Int.pow_succ]
  grind

/-- A byte above the end of a sufficiently large buffer must be zero. -/
theorem encoding_skip {n k : Nat} {x v : Int} {bs : List w8} (b : w8)
    (h : encodingState n x k (uint.Z b + 256 * v) bs) (hi : n ≤ k)
    (hfit : x < 256 ^ n) (hv : 0 ≤ v) :
    b = W8 0 ∧ encodingState n x (k + 1) v bs := by
  obtain ⟨hl, hz, he⟩ := h
  have hp : (256 : Int) ^ n ≤ 256 ^ k := by
    have hcast := Int.ofNat_le.mpr (Nat.pow_le_pow_right (n := 256) (by decide) hi)
    rw [Int.natCast_pow, Int.natCast_pow] at hcast
    exact hcast
  have hn := byteValue_nonneg bs
  have hb : 0 ≤ uint.Z b := by word
  have hv' : uint.Z b + 256 * v < 1 := by
    apply Int.lt_of_not_ge
    intro hc
    have := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ (256 : Int) ^ k from Int.pow_nonneg (by decide))
    omega
  refine ⟨by word, hl, fun i _ => hz i (by omega), ?_⟩
  rw [show uint.Z b = 0 by omega] at he
  rw [Int.pow_succ]
  grind

theorem byte_shift (d : w64) :
    uint.Z d = uint.Z (W8 (uint.Z d)) + 256 * uint.Z (d >>> W64 8) := by word

theorem trim_zeros (bs : List w8) (i : Nat) (hz : ∀ j, j < i → bs[j]? = some (W8 0)) :
    byteValue (bs.drop i) = byteValue bs := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp (hz i (by omega))
    have h := ih (fun j hj => hz j (by omega))
    rw [List.drop_eq_getElem_cons hi, he, byteValue_cons, show uint.Z (W8 0) = 0 from rfl,
      Int.mul_zero, Int.zero_add] at h
    exact h

end Perennial.math.big
