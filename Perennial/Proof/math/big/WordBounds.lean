/-
The address-space bound on a Go magnitude, for sizing temporary slices.
-/
module

public import Perennial.Proof.math.big.Base
public import Perennial.Golang.Theory.UnsafeString

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]


/-- A slice of 64-bit words fits in the address space, so adding the four words
of spare capacity in nat.make cannot overflow an int when copying it. -/
theorem math.big.words_bound (s : GoSlice) (dq : DFrac) (ws : List w64) :
    (s ↦*{dq} ws : IProp GF) ⊢ ⌜8 * sint.Z s.len ≤ maxAddr⌝ := by
  iintro H
  ihave %hl := ownSlice_len $$ H
  have hlen : (ws.length : Int) = sint.Z s.len := by rw [hl.1]; word
  by_cases h : ws = []
  · ipureintro; simp [h] at hlen; unfold maxAddr; omega
  rw [ownSlice_unseal]
  unfold ownSliceDef
  icases H with (%he | ⟨H, -⟩)
  · exact absurd he.2 h
  ihave %hp := typedPointsto_array_pos s.ptr _ (array.mk (sint.Z s.len) ws) dq h $$ H
  icases (typedPointsto_array_bytes go.uint64 (.scalar _ _ .isPlainScalar_uint64)
    s.ptr _ (array.mk (sint.Z s.len) ws) dq hp).1 $$ H with ⟨-, Hb⟩
  have size : ∀ l : List w64, (l.flatMap encode).length = 8 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons w l ih => simp [ih, Nat.mul_add, Nat.add_comm]
  have hn : ws.flatMap encode ≠ [] := by
    intro he
    have := size ws
    rw [he] at this
    simp at this
    exact h (List.eq_nil_of_length_eq_zero (by omega))
  icases bytesPointsto_addr_bounds s.ptr dq _ hn $$ Hb with %hb
  ipureintro
  have := size ws
  omega

end proof

end Perennial
