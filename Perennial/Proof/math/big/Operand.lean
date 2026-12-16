/-
Inputs of magnitude arithmetic can be the receiver itself. Resizing either
preserves that alias or gives the caller the old storage to read separately.
-/
module

public import Perennial.Proof.math.big.Vector
public import Perennial.Proof.math.big.WordBounds

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- No separate fraction means that this operand is the receiver. -/
def sameInput (d : Option DFrac) (s x : GoSlice) (ws xs : List w64) : Prop :=
  d = none → x = s ∧ xs = ws

def resizedInput (d : Option DFrac) (s : GoSlice) (n : w64) : Option DFrac :=
  if sint.Z n ≤ sint.Z s.cap then d else some (d.getD (DFrac.own (1 : Qp).half))

section ownership
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]

variable [sem : go.Semantics]

omit [GooseSemantics] in
theorem resized_prefix (s x z : GoSlice) (ws xs : List w64) (d : Option DFrac) (n : w64)
    (ha : sameInput d s x ws xs)
    (hr : sint.Z n ≤ sint.Z s.cap → z = slice.slice s w64 (W64 0) n)
    (hd : resizedInput d s n = none) :
    x = slice.slice z w64 (W64 0) x.len := by
  unfold resizedInput at hd
  split at hd
  · rename_i h
    obtain ⟨rfl, _⟩ := ha hd
    rw [hr h, slice_slice_zero _ _ _ _ (by decide), ← slice_slice_trivial (V := w64)]
  contradiction

def operand (d : Option DFrac) (x : GoSlice) (xs : List w64) : IProp GF :=
  match d with
  | none => iprop(True)
  | some dq => iprop(x ↦*{dq} xs)

theorem operand_info (s x : GoSlice) (ws xs : List w64) (d : Option DFrac)
    (ha : sameInput d s x ws xs) :
    (s ↦* ws ∗ operand d x xs : IProp GF) ⊢
      ⌜(xs.length : Int) = sint.Z x.len ∧ sint.Z x.len ≤ sint.Z x.cap ∧
        8 * sint.Z x.len ≤ maxAddr⌝ := by
  iintro ⟨Hs, Hx⟩
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    ihave %hl := ownSlice_len $$ Hs
    ihave %hw := ownSlice_wf $$ Hs
    ihave %hb := words_bound $$ Hs
    ipureintro
    exact ⟨by rw [hl.1]; word, hw.2, hb⟩
  | some dq =>
    simp only [operand]
    ihave %hl := ownSlice_len $$ Hx
    ihave %hw := ownSlice_wf $$ Hx
    ihave %hb := words_bound $$ Hx
    ipureintro
    exact ⟨by rw [hl.1]; word, hw.2, hb⟩

/-- Each aliased input can use half of the old allocation after a resize. -/
theorem operand_resize (s x r : GoSlice) (ws xs vs : List w64) (d : Option DFrac)
    (n : w64) (ha : sameInput d s x ws xs) (hl : xs.length ≤ sint.nat n)
    (hr : sint.Z n ≤ sint.Z s.cap →
      r = slice.slice s w64 (W64 0) n ∧ vs.take ws.length = ws.take (sint.nat n)) :
    (operand d x xs ∗ (if sint.Z n ≤ sint.Z s.cap then iprop(True)
      else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)) : IProp GF) ⊢
    operand (resizedInput d s n) x xs ∗
      ⌜resizedInput d s n = none → x.ptr = r.ptr ∧ xs = vs.take xs.length⌝ := by
  unfold resizedInput
  iintro ⟨Hx, Ho⟩
  by_cases h : sint.Z n ≤ sint.Z s.cap
  · simp only [ite_eq_left h]
    iframe
    ipureintro
    intro hd
    obtain ⟨rfl, rfl⟩ := ha hd
    obtain ⟨rfl, he⟩ := hr h
    refine ⟨?_, by rw [he, List.take_of_length_le hl]⟩
    simp only [slice.slice, sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
  simp only [ite_eq_right h]
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    simp only [operand, Option.getD]
    iframe
    ipureintro
    simp
  | some dq =>
    simp only [operand, Option.getD]
    iframe
    ipureintro
    simp

theorem operand_restore (d : Option DFrac) (s x : GoSlice) (n : w64) (xs : List w64) :
    (operand (resizedInput d s n) x xs : IProp GF) ⊢ operand d x xs := by
  unfold resizedInput
  split
  · exact .rfl
  cases d with
  | none => unfold operand; iintro _; ipureintro; trivial
  | some dq => exact .rfl

theorem split_old_words (s : GoSlice) (ws : List w64) (n : w64) :
    (if sint.Z n ≤ sint.Z s.cap then iprop(True) else iprop(s ↦* ws) : IProp GF) ⊢
      (if sint.Z n ≤ sint.Z s.cap then iprop(True)
        else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)) ∗
      (if sint.Z n ≤ sint.Z s.cap then iprop(True)
        else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)) := by
  split
  · iintro _; ipureintro; trivial
  rw [dfrac_own_half_half 1]
  exact ((ownSlice_dfractional _ _).dfractional _ _).1

/-- A nonempty input held separately cannot start at the destination. -/
theorem words_ne (z x : GoSlice) (zs xs : List w64) (dq : DFrac)
    (hz : 0 < zs.length) (hx : 0 < xs.length) :
    (z ↦* zs ∗ x ↦*{dq} xs : IProp GF) ⊢ ⌜x.ptr ≠ z.ptr⌝ := by
  iintro ⟨Hz, Hx⟩
  by_cases he : x.ptr = z.ptr
  · icases ownSlice_elem_acc 0 _ z _ zs (by decide) (List.getElem?_eq_getElem hz) $$ Hz with ⟨Hz, -⟩
    icases ownSlice_elem_acc 0 _ x _ xs (by decide) (List.getElem?_eq_getElem hx) $$ Hx with ⟨Hx, -⟩
    unfold sliceIndexRef
    rw [he]
    icases typedPointsto_own_false (V := w64) (by decide) $$ [$Hz $Hx] with %h
    contradiction
  ipureintro
  exact he

/-- Convert the caller's alias information to the pointer comparison used by
the word routines. The wand returns the input to the caller's convention. -/
theorem operand_vector (z x : GoSlice) (zs xs : List w64) (d : Option DFrac)
    (hz : 0 < zs.length) (hl : xs.length = zs.length)
    (ha : d = none → x.ptr = z.ptr ∧ xs = zs) :
    (z ↦* zs ∗ operand d x xs : IProp GF) ⊢
      z ↦* zs ∗ otherWords z x xs (d.getD (DFrac.own 1)) ∗
      (otherWords z x xs (d.getD (DFrac.own 1)) -∗ operand d x xs) ∗
      ⌜x.ptr = z.ptr → xs = zs⌝ := by
  iintro ⟨Hz, Hx⟩
  cases d with
  | none =>
    obtain ⟨he, hv⟩ := ha rfl
    simp only [otherWords, he, ↓reduceIte, operand]
    iframe
    isplit
    · iintro _; ipureintro; trivial
    ipureintro
    exact fun _ => hv
  | some dq =>
    simp only [operand, Option.getD]
    ihave %he := words_ne z x zs xs dq hz (by omega) $$ [$Hz $Hx]
    simp only [otherWords, ite_eq_right he]
    iframe
    isplit
    · iintro H; iframe
    ipureintro
    exact fun h => absurd h he
/-- Copying a whole slice onto itself leaves every word in place. -/
theorem wp_copy_self {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) w64 t]
    (x : GoSlice) (xs : List w64) :
    {{ (x ↦* xs : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #x)) (Val #x))
    {{ (n : w64), RET #n; x ↦* xs }} := by
  iintro %Φ Hx HΦ
  ihave %hl := ownSlice_len $$ Hx
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z x.len ∧ sint.Z x.len ≤ sint.Z x.len :=
    by word
  have h := wp_slice_copy_within (s := .NotStuck) (E := ⊤) (st := st) (t := t) (GF := GF) x xs (W64 0) x.len
    (W64 0) x.len hb hb
  rw [← slice_slice_trivial (V := w64)] at h
  wp_apply h $$ Hx as %n ⟨-, Hx⟩
  simp only [subslice, ← hl.1, Nat.sub_zero,
    List.take_zero, List.drop_zero, List.take_length, List.drop_length, List.nil_append, List.append_nil]
  iapply HΦ
  iframe
theorem operand_split (d : Option DFrac) (x : GoSlice) (xs : List w64) (k : w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z x.len) :
    (operand d x xs : IProp GF) ⊣⊢
      operand d (slice.slice x w64 (W64 0) k) (xs.take (sint.nat k)) ∗
      operand d (slice.slice x w64 k x.len) (xs.drop (sint.nat k)) := by
  cases d with
  | none =>
    unfold operand
    constructor
    · iintro _; ipureintro; trivial
    · iintro _; ipureintro; trivial
  | some dq => exact ownSlice_split_all k x dq xs hk

theorem combine_words (s : GoSlice) (k : w64) (xs ys : List w64)
    (hl : xs.length = sint.nat k) (hb : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z s.len) :
    (slice.slice s w64 (W64 0) k ↦* xs ∗ slice.slice s w64 k s.len ↦* ys : IProp GF) ⊢
      s ↦* (xs ++ ys) := by
  iintro ⟨Hx, Hy⟩
  iapply ownSlice_trivial_slice_2
  iapply ownSlice_combine k s _ xs ys (W64 0) s.len ⟨by rw [hl]; word, by decide, by word, hb.2⟩ $$ Hx
  iframe

/-- Copy the source into a destination at least as long. An in-place
resize can leave the source as a prefix of the destination. -/
theorem wp_copy_operand {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) w64 t]
    (z x : GoSlice) (zs xs : List w64) (d : Option DFrac)
    (hx : (xs.length : Int) = sint.Z x.len) (hl : xs.length ≤ zs.length)
    (ha : d = none → x = slice.slice z w64 (W64 0) x.len ∧ xs = zs.take xs.length) :
    {{ (z ↦* zs ∗ operand d x xs : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #z)) (Val #x))
    {{ (n : w64), RET #n; z ↦* (xs ++ zs.drop xs.length) ∗ operand d x xs }} := by
  iintro %Φ ⟨Hz, Hx⟩ HΦ
  cases d with
  | some dq =>
    simp only [operand]
    wp_apply wp_slice_copy $$ [$Hz $Hx] as %n ⟨-, Hz, Hx⟩
    rw [List.take_of_length_le hl]
    iapply HΦ
    iframe
  | none =>
    obtain ⟨he, hv⟩ := ha rfl
    ihave %hz := ownSlice_len $$ Hz
    have lb : (zs.length : Int) = sint.Z z.len := by rw [hz.1]; word
    have h := wp_slice_copy_within (s := .NotStuck) (E := ⊤) (st := st) (t := t) (GF := GF)
      z zs (W64 0) z.len (W64 0) x.len ⟨by decide, by word, by omega⟩ ⟨by decide, by word, by omega⟩
    rw [← slice_slice_trivial (V := w64), ← he] at h
    wp_apply h $$ Hz as %n ⟨-, Hz⟩
    have lx : sint.nat x.len = xs.length := by word
    simp only [subslice, lx, ← hz.1, Nat.sub_zero, List.take_zero, List.drop_zero, List.take_length,
      List.drop_length, List.nil_append, List.append_nil, ← hv, List.take_of_length_le hl]
    iapply HΦ
    iframe
end ownership

end Perennial.math.big
