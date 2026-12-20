/-
Tracking the original backing array through a magnitude operation.
A nested expression such as z.add(z.or(x, y), one) still uses the
original slice header as the outer receiver.
-/
module

public import Perennial.Proof.math.big.Operand

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Either r reuses the original storage, or the original storage is still owned. -/
def oldStorage (s r : GoSlice) (ws : List w64) : IProp GF :=
  iprop(⌜s.ptr = r.ptr ∧ s.cap = r.cap ∧ 0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap⌝ ∨
        (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1)))

theorem recover_storage (s z r : GoSlice) (ws : List w64) (n : w64)
    (hs : 0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap)
    (hz : sint.Z n ≤ sint.Z s.cap → z = slice.slice s w64 (W64 0) n)
    (hr : r = slice.slice z w64 (W64 0) r.len) :
    ((if sint.Z n ≤ sint.Z s.cap then iprop(True) else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)) ∗
     (if sint.Z n ≤ sint.Z s.cap then iprop(True) else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)) ∗
     (if sint.Z n ≤ sint.Z s.cap then iprop(True) else ownSliceCap w64 s (DFrac.own 1)) :
      IProp GF) ⊢ oldStorage s r ws := by
  unfold oldStorage
  split
  · rename_i h
    iintro _
    ileft
    ipureintro
    rw [hr, hz h, slice_slice_zero _ _ _ _ (by decide)]
    refine ⟨?_, (slice_prefix_len _ _).2.symm, hs⟩
    simp only [slice.slice, sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
  iintro ⟨Hx, Hy, Hc⟩
  iright
  iframe Hc
  rw [dfrac_own_half_half 1]
  iapply ((ownSlice_dfractional _ _).dfractional _ _).2
  iframe

/-- The common prefix survives even when the destination is shorter
than this input. Reallocated words are borrowed for the duration of the loop. -/
theorem borrow_resized (s x z : GoSlice) (ws xs zs : List w64) (d : Option DFrac)
    (n : w64) (ha : sameInput d s x ws xs) (hl : zs.length = sint.nat n)
    (hr : sint.Z n ≤ sint.Z s.cap →
      z = slice.slice s w64 (W64 0) n ∧ zs.take ws.length = ws.take (sint.nat n)) :
    (operand d x xs ∗ (if sint.Z n ≤ sint.Z s.cap then iprop(True)
      else iprop(s ↦*{DFrac.own (1 : Qp).half} ws)) : IProp GF) ⊢
    operand (resizedInput d s n) x xs ∗
    (operand (resizedInput d s n) x xs -∗ operand d x xs ∗
      (if sint.Z n ≤ sint.Z s.cap then iprop(True) else iprop(s ↦*{DFrac.own (1 : Qp).half} ws))) ∗
    ⌜resizedInput d s n = none → x.ptr = z.ptr ∧
      ∀ j, j < xs.length → j < zs.length → zs[j]? = xs[j]?⌝ := by
  unfold resizedInput
  iintro ⟨Hx, Ho⟩
  by_cases h : sint.Z n ≤ sint.Z s.cap
  · simp only [ite_eq_left h]
    iframe Hx
    isplitl
    · iintro Hx; iframe
    ipureintro
    intro hd
    obtain ⟨rfl, rfl⟩ := ha hd
    obtain ⟨rfl, he⟩ := hr h
    refine ⟨?_, ?_⟩
    · simp only [slice.slice, sliceIndexRef, show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0]
    intro j hj hj'
    have e := congrArg (fun vs => vs[j]?) he
    simp only [List.getElem?_take, ite_eq_left hj, ite_eq_left (show j < sint.nat n by omega)] at e
    exact e
  simp only [ite_eq_right h]
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    simp only [operand, Option.getD]
    iframe Ho
    isplitl
    · iintro Ho; iframe
    ipureintro; simp
  | some dq =>
    simp only [operand, Option.getD]
    iframe Hx
    isplitl
    · iintro Hx; iframe
    ipureintro; simp

theorem wp_read_operand [package_sem : math.big.Assumptions]
    (z x : GoSlice) (zs xs : List w64) (d : Option DFrac)
    (i : Int) (w : w64) (hi : 0 ≤ i) (hx : xs[i.toNat]? = some w)
    (ha : d = none → x.ptr = z.ptr ∧ zs[i.toNat]? = xs[i.toNat]?) :
    {{ (z ↦* zs ∗ operand d x xs : IProp GF) }}
      (App (Val (GoInstruction (GoLoad Word.ty))) (Val #(sliceIndexRef w64 i x)))
    {{ RET #w; z ↦* zs ∗ operand d x xs }} := by
  wp_start as ⟨Hz, Hx⟩
  cases d with
  | none =>
    obtain ⟨he, hv⟩ := ha rfl
    rw [show sliceIndexRef w64 i x = sliceIndexRef w64 i z by unfold sliceIndexRef; rw [he]]
    wp_apply wp_load_slice_index z i zs _ w hi $$ [Hz] as Hz
    · iframe; ipureintro; exact hv.trans hx
    iapply HΦ
    iframe
  | some dq =>
    simp only [operand]
    wp_apply wp_load_slice_index x i xs dq w hi $$ [Hx] as Hx
    · iframe; ipureintro; exact hx
    iapply HΦ
    iframe

/-- Copy the unmatched high words. When the longer input aliases the
destination, the operation copies an unchanged suffix onto itself. -/
theorem wp_copy_tail {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) w64 t]
    (z x : GoSlice) (zs xs : List w64) (d : Option DFrac) (k : w64)
    (hx : x.len = z.len) (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len)
    (ha : d = none → x = z ∧ ∀ i, sint.nat k ≤ i → zs[i]? = xs[i]?) :
    {{ (z ↦* zs ∗ operand d x xs : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #(slice.slice z w64 k z.len)))
        (Val #(slice.slice x w64 k x.len)))
    {{ (n : w64), RET #n; z ↦* (zs.take (sint.nat k) ++ xs.drop (sint.nat k)) ∗ operand d x xs }} := by
  iintro %Φ ⟨Hz, Hx⟩ HΦ
  cases d with
  | some dq =>
    simp only [operand]
    wp_apply wp_copy_suffix z x zs xs dq k hx hk $$ [$Hz $Hx] as %n ⟨Hz, Hx⟩
    iapply HΦ
    iframe
  | none =>
    obtain ⟨hp, ht⟩ := ha rfl
    rw [restore_eq _ _ _ ht, show slice.slice x w64 k x.len = slice.slice z w64 k z.len by
      rw [hp]]
    icases (ownSlice_split_all k z _ zs hk).1 $$ Hz with ⟨Hl, Hh⟩
    wp_apply wp_copy_self $$ Hh as %n Hh
    iapply HΦ
    iframe Hx
    iapply (ownSlice_split_all k z _ zs hk).2
    iframe

end Perennial.math.big
