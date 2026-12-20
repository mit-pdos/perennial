/- Exponentiation may use the exponent itself as its destination. -/
module

public import Perennial.Proof.math.big.PowerSign

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def exponentSlot (p l : Loc) (z y : Int) : IProp GF :=
  if p = l then iprop(⌜z = y⌝) else ownInt l y

theorem exponent_sign (p l : Loc) (z y : Int) :
    (ownInt p z ∗ exponentSlot p l z y : IProp GF) ⊢ ∃ a : Int', l ↦ a ∗
      (l ↦ a -∗ ownInt p z ∗ exponentSlot p l z y) ∗ ⌜a.neg' = decide (y < 0)⌝ := by
  unfold exponentSlot
  iintro ⟨Hp,Hl⟩
  by_cases eq : p = l
  · subst l; simp only [↓reduceIte]
    icases Hl with %hz; subst z
    icases read_int p y $$ Hp with ⟨%v,Hp,Hret,%hv⟩
    iexists v; iframe Hp
    isplitl
    · iintro Hp; ihave Hp := Hret $$ Hp; iframe; ipureintro; rfl
    ipureintro; exact hv
  rw [ite_eq_right eq]
  icases read_int l y $$ Hl with ⟨%v,Hl,Hret,%hv⟩
  iexists v; iframe Hl
  isplitl
  · iintro Hl; ihave Hl := Hret $$ Hl; iframe
  ipureintro; exact hv

theorem exponent_buffer (s x : GoSlice) (ws : List w64) :
    (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) : IProp GF) ⊢
      powerBuffer s x s ws ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) := by
  iintro ⟨Hs,Hsc⟩
  unfold powerBuffer
  by_cases pos : 0 < sint.Z s.cap
  · iframe Hs Hsc; iright; ipureintro; exact ⟨.inr rfl,pos⟩
  ihave %wf := ownSlice_wf $$ Hs
  ihave %hl := ownSlice_len $$ Hs
  have empty := List.eq_nil_of_length_eq_zero (show ws.length = 0 by word)
  have zero : s.len = W64 0 := by word
  subst ws
  have split := ownSlice_split_all (GF := GF) (W64 0) s (DFrac.own 1) ([] : List w64) (by word)
  have h := slice_slice_trivial (V := w64) s
  rw [zero] at h
  rw [← h, ← slice_slice_trivial (V := w64)] at split
  icases split.1 $$ Hs with ⟨Hs,Ht⟩
  simp only [List.take_nil,List.drop_nil]
  iframe Ht Hsc; ileft; iframe Hs
  iapply ownSliceCap_empty s (by word) wf.1

theorem exponent_words (p l : Loc) (z y : Int) (x : GoSlice) :
    (ownInt p z ∗ exponentSlot p l z y : IProp GF) ⊢
      ∃ (v : Int') (ys : List w64), l ↦ v ∗ ⌜natNormalized ys ∧ natValue ys = (y.natAbs : Int)⌝ ∗
      (l ↦ v -∗ ∃ (d : Int') (ds : List w64), p ↦ d ∗ d.abs' ↦* ds ∗ ownSliceCap w64 d.abs' (DFrac.own 1) ∗
        (d.abs' ↦* ds ∗ ownSliceCap w64 d.abs' (DFrac.own 1) -∗
          powerBuffer d.abs' x v.abs' ds ∗ v.abs' ↦* ys ∗ ownSliceCap w64 v.abs' (DFrac.own 1) ∗
          (v.abs' ↦* ys ∗ ownSliceCap w64 v.abs' (DFrac.own 1) -∗ exponentSlot p l z y))) := by
  unfold exponentSlot ownInt
  iintro ⟨⟨%d,%ds,Hp,Hd,Hdc,%hd⟩,Hl⟩
  by_cases eq : p = l
  · subst l; simp only [↓reduceIte]
    icases Hl with %hz; subst z
    iexists d,ds; iframe Hp
    isplitr; · ipureintro; exact ⟨hd.2.1,power_magnitude hd.1⟩
    iintro Hp; iexists d,ds; iframe Hp Hd Hdc
    iintro H; icases exponent_buffer _ x _ $$ H with ⟨Hbuf,Hd,Hdc⟩
    iframe Hbuf Hd Hdc
    iintro _; ipureintro; rfl
  rw [ite_eq_right eq]
  icases Hl with ⟨%v,%ys,Hl,Hy,Hyc,%hy⟩
  iexists v,ys; iframe Hl
  isplitr; · ipureintro; exact ⟨hy.2.1,power_magnitude hy.1⟩
  iintro Hl; iexists d,ds; iframe Hp Hd Hdc
  iintro H; iframe Hy Hyc
  isplitl [H]; · unfold powerBuffer; ileft; iexact H
  iintro ⟨Hy,Hyc⟩; iexists v,ys; iframe; ipureintro; exact hy

end Perennial.math.big
