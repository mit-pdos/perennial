/-
A scratch magnitude can be reused or replaced. In both cases its caller
can recover the original buffer when the result is no longer needed.
-/
module

public import Perennial.Proof.math.big.Operand
public import Perennial.Proof.bytes.BufferBasics

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def backing (s r : GoSlice) : IProp GF :=
  iprop(⌜r = slice.slice s w64 (W64 0) r.len⌝ ∨
    ∃ ws : List w64, s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1))

theorem backing.recover (s r : GoSlice) (rs : List w64)
    (hw : 0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap) :
    (backing s r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) : IProp GF) ⊢
      ∃ ws : List w64, s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) := by
  unfold backing
  iintro ⟨(%hr | Hs), Hr, Hc⟩
  · have hc : r.cap = s.cap := by rw [hr, (slice_prefix_len _ _).2]
    have he : slice.slice r w64 (W64 0) s.len = s := by
      rw [hr, slice_slice_zero _ _ _ _ (by decide), ← slice_slice_trivial (V := w64)]
    icases bytes.ownSlice_reslice r rs s.len (by rw [hc]; exact hw) $$ [$Hr $Hc]
      with ⟨%ws, Hs, Hc, -⟩
    rw [he]
    iexists ws; iframe
  iexact Hs

theorem backing.make (s r : GoSlice) (ws : List w64) (n : w64)
    (h : sint.Z n ≤ sint.Z s.cap → r = slice.slice s w64 (W64 0) r.len) :
    ((if sint.Z n ≤ sint.Z s.cap then iprop(True) else iprop(s ↦* ws)) ∗
      (if sint.Z n ≤ sint.Z s.cap then iprop(True) else ownSliceCap w64 s (DFrac.own 1)) :
      IProp GF) ⊢ backing s r := by
  unfold backing
  split
  · iintro _
    ileft
    ipureintro; exact h (by assumption)
  iintro H
  iright; iexists ws; iexact H

def oldHalf (s : GoSlice) (ws : List w64) (n : w64) : IProp GF :=
  if sint.Z n ≤ sint.Z s.cap then iprop(True) else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)

def oldCap (s : GoSlice) (n : w64) : IProp GF :=
  if sint.Z n ≤ sint.Z s.cap then iprop(True) else ownSliceCap w64 s (DFrac.own 1)

/-- On reallocation the receiver can still be an input. Lend each
operand half the old slice and return that fraction after reading it. -/
theorem borrow_operand (s x r : GoSlice) (ws xs vs : List w64) (d : Option DFrac)
    (n : w64) (ha : sameInput d s x ws xs) (hl : xs.length ≤ sint.nat n)
    (hr : sint.Z n ≤ sint.Z s.cap →
      r = slice.slice s w64 (W64 0) n ∧ vs.take ws.length = ws.take (sint.nat n)) :
    (operand d x xs ∗ (if sint.Z n ≤ sint.Z s.cap then iprop(True)
      else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)) : IProp GF) ⊢
    operand (resizedInput d s n) x xs ∗
    (operand (resizedInput d s n) x xs -∗ operand d x xs ∗
      oldHalf s ws n) ∗
    ⌜resizedInput d s n = none → x.ptr = r.ptr ∧ xs = vs.take xs.length⌝ := by
  unfold oldHalf
  by_cases h : sint.Z n ≤ sint.Z s.cap
  · iintro H
    icases operand_resize s x r ws xs vs d n ha hl hr $$ H with ⟨Hx, %hx⟩
    simp only [resizedInput, ite_eq_left h] at hx ⊢
    iframe
    isplit
    · iintro Hx; iframe
    ipureintro; exact hx
  simp only [resizedInput, ite_eq_right h]
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    simp only [operand, Option.getD]
    iintro ⟨-, Hs⟩
    iframe
    isplit
    · iintro Hs; iframe
    ipureintro; simp
  | some dq =>
    simp only [operand, Option.getD]
    iintro ⟨Hx, Hs⟩
    iframe Hx
    isplit
    · iintro Hx; iframe
    ipureintro; simp

theorem backing.normalize (s z r : GoSlice) (ws : List w64) (n : w64)
    (hz : sint.Z n ≤ sint.Z s.cap → z = slice.slice s w64 (W64 0) n)
    (hr : r = slice.slice z w64 (W64 0) r.len) :
    (oldHalf s ws n ∗
     oldHalf s ws n ∗
     oldCap s n : IProp GF) ⊢ backing s r := by
  unfold oldHalf oldCap
  iintro ⟨Hx, Hy, Hc⟩
  iapply backing.make s r ws n (by
    intro h
    exact hr.trans (by rw [hz h, slice_slice_zero _ _ _ _ (by decide)]))
  iframe Hc
  split
  · ipureintro; trivial
  rw [dfrac_own_half_half 1]
  iapply ((ownSlice_dfractional _ _).dfractional _ _).2
  iframe

theorem backing.trans (t z r : GoSlice)
    (hw : 0 ≤ sint.Z t.len ∧ sint.Z t.len ≤ sint.Z t.cap) :
    (backing t z ∗ backing z r : IProp GF) ⊢ backing t r := by
  iintro ⟨Htz, Hzr⟩
  iunfold backing at Hzr
  icases Hzr with (%he | ⟨%zs, Hz, Hc⟩)
  · unfold backing
    icases Htz with (%ht | Ht)
    · ileft; ipureintro
      exact he.trans (by rw [ht, slice_slice_zero _ _ _ _ (by decide)])
    iright; iexact Ht
  ihave Hs := backing.recover t z zs hw $$ [$Htz $Hz $Hc]
  unfold backing
  iright
  iexact Hs

end Perennial.math.big
