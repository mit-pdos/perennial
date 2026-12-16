/-
Splitting a shift into its whole-word and intra-word components.
-/
module

public import Perennial.Proof.math.big.Shift
public import Perennial.Proof.math.big.Carry
public import Perennial.Proof.math.big.Operand

@[expose] public section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem shift_drop (xs : List w64) (k n : Nat) :
    natValue xs / 2 ^ (64 * k + n) = natValue (xs.drop k) / 2 ^ n := by
  rw [Int.pow_add, Int.pow_mul, ← Int.ediv_ediv_of_nonneg (Int.pow_nonneg (by decide))]
  change natValue xs / radix k / _ = _
  have hp : 0 < radix k := Int.pow_pos (by decide)
  by_cases h : k ≤ xs.length
  · have hv := natValue_append (xs.take k) (xs.drop k)
    have hlt := natValue_lt_radix (xs.take k)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left h] at hv
    rw [List.length_take, Nat.min_eq_left h] at hlt
    rw [hv, Int.add_mul_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (natValue_nonneg _) hlt, Int.zero_add]
  have hle : radix xs.length ≤ radix k := by
    unfold radix
    exact_mod_cast Nat.pow_le_pow_right (n := 2^64) (by decide) (show xs.length ≤ k by omega)
  rw [List.drop_eq_nil_of_le (by omega),
    Int.ediv_eq_zero_of_lt (natValue_nonneg _) (Int.lt_of_lt_of_le (natValue_lt_radix _) hle)]
  rfl

theorem shift_parts (u : w64) :
    u.toNat = 64 * (u / W64 64).toNat + (u % W64 64).toNat := by
  word

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

omit [GooseSemantics] in
theorem shift_source_right
    (x : GoSlice) (xs : List w64) (n k : w64) (hn : 0 ≤ sint.Z n) (hk : 0 ≤ sint.Z k) :
    shiftSource (fun i j => i ≤ j) (slice.slice x w64 (W64 0) n)
      (slice.slice x w64 k x.len) (slice.slice x w64 n x.len)
      (xs.take (sint.nat n)) (xs.drop (sint.nat k)) (xs.drop (sint.nat n)) := by
  intro i w h
  rw [List.getElem?_drop] at h
  by_cases hlt : sint.nat k + i < sint.nat n
  · left
    refine ⟨sint.nat k + i, by omega, by rw [List.getElem?_take, ite_eq_left hlt, h], ?_⟩
    simp only [sliceIndexRef, slice.slice, show sint.Z (W64 0) = 0 from rfl,
      go.arrayIndexRef_0, ← go.arrayIndexRef_add]
    congr 1
    unfold sint.nat sint.Z at *
    omega
  right
  refine ⟨sint.nat k + i - sint.nat n, ?_, ?_⟩
  · rw [List.getElem?_drop, Nat.add_sub_of_le (by omega), h]
  simp only [sliceIndexRef, slice.slice, ← go.arrayIndexRef_add]
  congr 1
  unfold sint.nat sint.Z at *
  omega

theorem same_words (z x : GoSlice) (zs xs : List w64) (d : Option DFrac)
    (ha : sameInput d z x zs xs)
    (h : z.len = x.len ∧ 0 < sint.Z z.len ∧ z.ptr = x.ptr) :
    (z ↦* zs ∗ operand d x xs : IProp GF) ⊢ ⌜zs = xs⌝ := by
  iintro ⟨Hz, Hx⟩
  cases d with
  | none => ipureintro; exact (ha rfl).2.symm
  | some dq =>
    simp only [operand, ownSlice_unseal, ownSliceDef]
    icases Hz with (%he | ⟨Hz, -⟩)
    · have := h.2.1; rw [he.1] at this; exact absurd this (by decide)
    icases Hx with (%he | ⟨Hx, -⟩)
    · have := h.2.1; rw [h.1, he.1] at this; exact absurd this (by decide)
    rw [h.1, h.2.2]
    icombine Hz Hx gives %heq
    ipureintro
    exact congrArg GoArray.arr heq

end Perennial.math.big
