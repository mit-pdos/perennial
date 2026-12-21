/-
Word-vector arithmetic. The output may start at either input. Separate
inputs are read fractionally, so the two inputs may also coincide.
-/
module

public import Perennial.Proof.math.big.Base

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- Place value of word i. -/
def radix (i : Nat) : Int := (2 ^ 64) ^ i

theorem radix_succ (i : Nat) : radix (i + 1) = radix i * 2 ^ 64 := Int.pow_succ _ _

theorem natValue_snoc (ws : List w64) (w : w64) :
    natValue (ws ++ [w]) = natValue ws + radix ws.length * uint.Z w := by
  induction ws with
  | nil => simp [natValue, radix]
  | cons x xs ih =>
    rw [List.cons_append, natValue, ih, natValue, List.length_cons, radix_succ]
    grind

theorem natValue_take_step (ws : List w64) (i : Nat) (w : w64) (h : ws[i]? = some w) :
    natValue (ws.take (i + 1)) = natValue (ws.take i) + radix i * uint.Z w := by
  have hi : i < ws.length := by
    apply Nat.lt_of_not_le
    intro he
    rw [List.getElem?_eq_none he] at h
    contradiction
  rw [List.take_add_one, h]
  change natValue (ws.take i ++ [w]) = _
  rw [natValue_snoc, List.length_take, Nat.min_eq_left (by omega)]

theorem natValue_store_step (ws : List w64) (i : Nat) (w : w64) (h : i < ws.length) :
    natValue ((ws.set i w).take (i + 1)) =
      natValue (ws.take i) + radix i * uint.Z w := by
  rw [natValue_take_step _ _ w (List.getElem?_set_self h), List.take_set_of_le (Nat.le_refl _)]

theorem natValue_append (xs ys : List w64) :
    natValue (xs ++ ys) = natValue xs + radix xs.length * natValue ys := by
  induction xs with
  | nil => simp [natValue, radix]
  | cons x xs ih =>
    rw [List.cons_append, natValue, ih, natValue, List.length_cons, radix_succ]
    grind

/-- Restoring the unprocessed suffix preserves the difference of the prefixes. -/
theorem natValue_restore (rs xs : List w64) (i : Nat) (hl : rs.length = xs.length) :
    natValue (rs.take i ++ xs.drop i) - natValue xs =
      natValue (rs.take i) - natValue (xs.take i) := by
  have h := natValue_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop, List.length_take] at h
  rw [natValue_append, List.length_take, hl]
  omega

theorem restore_eq (rs xs : List w64) (i : Nat) (ht : ∀ n, i ≤ n → rs[n]? = xs[n]?) :
    rs.take i ++ xs.drop i = rs := by
  have he : rs.drop i = xs.drop i := by
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_drop, List.getElem?_drop, ht _ (by omega)]
  rw [← he, List.take_append_drop]

section ownership
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- An input starting at the destination is owned through the destination. -/
def otherWords (z x : GoSlice) (xs : List w64) (dq : DFrac) : IProp GF :=
  if x.ptr = z.ptr then iprop(True) else iprop(x ↦*{dq} xs)

theorem otherWords_length (z x : GoSlice) (zs xs : List w64) (dq : DFrac)
    (hx : x.len = z.len) (hz : zs.length = sint.nat z.len) (ha : x.ptr = z.ptr → xs = zs) :
    (otherWords z x xs dq : IProp GF) ⊢ ⌜xs.length = zs.length⌝ := by
  unfold otherWords
  split
  · rename_i h
    iintro _
    ipureintro
    rw [ha h]
  iintro H
  ihave %hl := ownSlice_len $$ H
  ipureintro
  rw [hl.1, hx, hz]

/-- A forward traversal has not written the current input word yet. -/
theorem wp_read_input [package_sem : math.big.Assumptions] (z x : GoSlice) (zs xs : List w64) (dq : DFrac)
    (i : Int) (w : w64) (hi : 0 ≤ i) (hx : xs[i.toNat]? = some w)
    (ha : x.ptr = z.ptr → zs[i.toNat]? = xs[i.toNat]?) :
    {{ (z ↦* zs ∗ otherWords z x xs dq : IProp GF) }}
      (App (Val (GoInstruction (GoLoad Word.ty))) (Val #(sliceIndexRef w64 i x)))
    {{ RET #w; z ↦* zs ∗ otherWords z x xs dq }} := by
  wp_start as ⟨Hz, Hx⟩
  unfold otherWords
  by_cases he : x.ptr = z.ptr
  · rw [ite_eq_left he, show sliceIndexRef w64 i x = sliceIndexRef w64 i z by
      unfold sliceIndexRef; rw [he]]
    wp_apply wp_load_slice_index z i zs _ w hi $$ [Hz] as Hz
    · iframe; ipureintro; exact (ha he).trans hx
    iapply HΦ
    iframe
  rw [ite_eq_right he]
  wp_apply wp_load_slice_index x i xs dq w hi $$ [Hx] as Hx
  · iframe; ipureintro; exact hx
  iapply HΦ
  iframe

/-- Copy the untouched suffix when propagating a carry or borrow stops early. -/
theorem wp_copy_suffix {st t : go.GoType}
    [st ↓u go.SliceType t] [IntoValTyped (GF := GF) w64 t]
    (z x : GoSlice) (rs xs : List w64) (dq : DFrac) (k : w64)
    (hx : x.len = z.len) (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len) :
    {{ (z ↦* rs ∗ x ↦*{dq} xs : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #(slice.slice z w64 k z.len)))
        (Val #(slice.slice x w64 k x.len)))
    {{ (n : w64), RET #n; z ↦* (rs.take (sint.nat k) ++ xs.drop (sint.nat k)) ∗
        x ↦*{dq} xs }} := by
  iintro %Φ ⟨Hz, Hx⟩ HΦ
  ihave %hr := ownSlice_len $$ Hz
  ihave %hl := ownSlice_len $$ Hx
  have hxk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.len := by rw [hx]; exact hk
  have he : (rs.drop (sint.nat k)).length = (xs.drop (sint.nat k)).length := by
    rw [List.length_drop, List.length_drop, hr.1, hl.1, hx]
  have ht : (rs.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, hr.1, Nat.min_eq_left (by word)]
  icases (ownSlice_split_all k z _ _ hk).1 $$ Hz with ⟨Hz₁, Hz₂⟩
  icases (ownSlice_split_all k x _ _ hxk).1 $$ Hx with ⟨Hx₁, Hx₂⟩
  wp_apply wp_slice_copy_int $$ [$Hz₂ $Hx₂] as %n ⟨-, Hz₂, Hx₂⟩
  rw [he, List.take_length, List.drop_of_length_le (Nat.le_of_eq he), List.append_nil]
  iapply HΦ
  isplitl [Hz₁ Hz₂]
  · iapply (ownSlice_split_all k z _ _ hk).2
    rw [List.take_left' ht, List.drop_left' ht]
    iframe
  iapply (ownSlice_split_all k x _ _ hxk).2
  iframe
end ownership

end Perennial.math.big
