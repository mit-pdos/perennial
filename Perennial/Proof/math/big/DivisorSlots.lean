/- A prefix of immutable powers followed by zeroed table slots under the lock. -/
module

public import Perennial.Proof.math.big.DivisorTable

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def published (full : GoSlice) (ds : List divisor) :=
  slice.slice full divisor (W64 0) (W64 ds.length)

def unused (full : GoSlice) (i : Nat) : IProp GF :=
  iprop(slice.slice full divisor (W64 i) full.len ↦*
    List.replicate (full.len.toNat-i) (zero_val divisor))

theorem conversionTable.snoc (full : GoSlice) (b : Nat) (ds : List divisor) (d : divisor)
    (ws : List w64) (room : ds.length < 2^63-1) (entry : DivisorEntry b ds.length d ws) :
    (conversionTable (published (sem := sem) full ds) b ds ∗
      slice.slice full divisor (W64 ds.length) (W64 (ds.length+1:Nat)) ↦*□ [d] ∗
      d.bbb' ↦*□ ws ∗ ownSliceCap w64 d.bbb' DFrac.discard : IProp GF) ⊢
      conversionTable (published (sem := sem) full (ds ++ [d])) b (ds ++ [d]) := by
  unfold conversionTable published
  iintro ⟨⟨#Hpre,#Hall⟩,#Hlast,#Hw,#Hc⟩
  rw [List.length_append,List.length_singleton]
  isplit
  · iapply (ownSlice_split (W64 ds.length) full DFrac.discard _ _ _ (by word)).2
    rw [show sint.nat (W64 (ds.length:Int)) - sint.nat (W64 0) = ds.length by word,
      List.take_left,List.drop_left]
    iframe Hpre Hlast
  imodintro; iintro %j %e %get
  by_cases lt : j < ds.length
  · rw [List.getElem?_append_left lt] at get
    iapply Hall $$ %j %e; ipureintro; exact get
  rw [List.getElem?_append_right (by omega)] at get
  have eq : j = ds.length := by
    obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp get
    simp at h; omega
  subst j; simp at get; subst e
  iexists ws; iframe Hw Hc; ipureintro; exact entry

theorem unused.first (full : GoSlice) (i : Nat) (pos : 0 ≤ sint.Z full.len)
    (room : i < full.len.toNat) :
    (unused full i : IProp GF) ⊢
      sliceIndexRef divisor i full ↦ zero_val divisor ∗ unused full (i+1) ∗
      (∀ d : divisor, sliceIndexRef divisor i full ↦ d -∗
        slice.slice full divisor (W64 i) (W64 (i+1:Nat)) ↦* [d]) := by
  unfold unused
  iintro H
  icases (ownSlice_split (W64 (i+1:Nat)) full (DFrac.own 1)
    (List.replicate (full.len.toNat-i) (zero_val divisor)) (W64 i) full.len (by word)).1 $$ H
    with ⟨Hfirst,Hrest⟩
  rw [show sint.nat (W64 (↑(i+1):Int)) - sint.nat (W64 (i:Int)) = 1 by word,
    show full.len.toNat-i = full.len.toNat-(i+1)+1 by omega,List.replicate_succ,
    List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero]
  icases ownSlice_elem_acc 0 (zero_val divisor) _ _ _ (by decide) rfl $$ Hfirst with ⟨Hd,Hu⟩
  simp only [sliceIndexRef,slice.slice,go.arrayIndexRef_0,show sint.Z (W64 (i:Int)) = i by word]
  iframe

theorem unused.peek (full : GoSlice) (i : Nat) (k : w64) (pos : 0 ≤ sint.Z full.len)
    (range : i ≤ sint.nat k ∧ 0 ≤ sint.Z k ∧ sint.Z k < sint.Z full.len) :
    (unused full i : IProp GF) ⊢
      sliceIndexRef divisor (sint.Z k) full ↦ zero_val divisor ∗
        (sliceIndexRef divisor (sint.Z k) full ↦ zero_val divisor -∗ unused full i) := by
  unfold unused
  let j := sint.Z k - (i : Int)
  have lt : j.toNat < full.len.toNat-i := by unfold j; word
  let zeros := List.replicate (full.len.toNat-i) (zero_val divisor)
  have get : zeros[j.toNat]? = some (zero_val divisor) := by
    simp [zeros,lt]
  iintro H
  icases ownSlice_elem_acc j (zero_val divisor) _ _ _ (by unfold j; word) get $$ H with ⟨Hd,Hu⟩
  simp only [sliceIndexRef,slice.slice,← go.arrayIndexRef_add,show sint.Z (W64 (i:Int)) + j = sint.Z k by
    unfold j; word]
  iframe Hd
  iintro Hd
  ihave H := Hu $$ %(zero_val divisor) Hd
  obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp get
  have eq : zeros.set j.toNat (zero_val divisor) = zeros := by
    conv => lhs; arg 3; rw [← e]
    rw [List.set_getElem_self]
  rw [eq]; iexact H

theorem conversionTable.load (full : GoSlice) (b : Nat) (ds : List divisor) (k : w64)
    (range : 0 ≤ sint.Z k ∧ k.toNat < ds.length) :
    (conversionTable (published (sem := sem) full ds) b ds : IProp GF) ⊢
      ∃ (d : divisor) (ws : List w64), sliceIndexRef divisor (sint.Z k) full ↦□ d ∗
        d.bbb' ↦*□ ws ∗ ownSliceCap w64 d.bbb' DFrac.discard ∗ ⌜DivisorEntry b k.toNat d ws⌝ := by
  unfold conversionTable published
  iintro ⟨#Ht,#Hd⟩
  have get := List.getElem?_eq_getElem range.2
  icases Hd $$ %k.toNat %ds[k.toNat] [] with ⟨%ws,Hw,Hc,%he⟩
  · ipureintro; exact get
  have get' : ds[(sint.Z k).toNat]? = some ds[k.toNat] := by
    rw [show (sint.Z k).toNat = k.toNat by word]; exact get
  icases ownSlice_elem_acc (sint.Z k) _ _ _ ds range.1 get' $$ Ht with ⟨H,-⟩
  iexists ds[k.toNat],ws
  simp only [sliceIndexRef,slice.slice,show sint.Z (W64 0) = 0 by decide,go.arrayIndexRef_0]
  iframe H Hw Hc; ipureintro; exact he

end Perennial.math.big
