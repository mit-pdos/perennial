/-
A recursive multiplication can borrow its caller's stack and test a fresh
temporary for aliasing against either input, even after reslicing.
-/
module

public import Perennial.Proof.math.big.PaddedProduct
public import Perennial.Proof.math.big.ProductChunk
public import Perennial.Proof.math.big.StackRelease

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

omit [GooseSemantics] in
/-- A subslice still ends at the same capacity address. -/
theorem apart_slice (t x : GoSlice) (i j : w64)
    (hi : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z x.cap)
    (h : apart (GF := GF) (hG := hG) t x) :
    apart (GF := GF) (hG := hG) t (slice.slice x w64 i j) := by
  rintro ⟨ht, hx, he⟩
  apply h
  change 0 < sint.Z (x.cap - i) at hx
  refine ⟨ht, by word, he.trans ?_⟩
  simp only [sliceIndexRef, slice.slice, ← go.arrayIndexRef_add]
  congr 1
  word

omit [GooseSemantics] in
theorem apart.symm {t x : GoSlice} (h : apart (GF := GF) (hG := hG) t x) :
    apart (GF := GF) (hG := hG) x t := by
  rintro ⟨hx, ht, he⟩
  exact h ⟨ht, hx, he.symm⟩

/-- A newly allocated temporary must also be apart from the output.
Karatsuba reuses part of the output as the two difference operands. -/
structure ProductFrame (s : GoSlice) (F : IProp GF) (z x y : GoSlice)
    (xs ys : List w64) (dx dy : DFrac) : Prop where
  borrow : ∀ zs : List w64, covers s (iprop(F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys))
  fresh : ∀ (t : GoSlice) (ts zs : List w64), t.cap = t.len →
    (t ↦* ts ∗ F ∗ z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys : IProp GF) ⊢
      ⌜apart (GF := GF) (hG := hG) t x ∧ apart (GF := GF) (hG := hG) t y ∧
        apart (GF := GF) (hG := hG) t z⌝

namespace ProductFrame

variable {s z x y : GoSlice} {F : IProp GF} {xs ys : List w64} {dx dy : DFrac}
variable (frame : ProductFrame s F z x y xs ys dx dy)
include frame

theorem swap : ProductFrame s F z y x ys xs dy dx := by
  constructor
  · intro zs
    have h := frame.borrow zs
    unfold covers at *
    iintro ⟨HF, Hz, Hy, Hx⟩
    icases h $$ [$HF $Hz $Hx $Hy] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx, Hy⟩
    iframe
  intro t ts zs ht
  iintro ⟨Ht, HF, Hz, Hy, Hx⟩
  ihave %h := frame.fresh t ts zs ht $$ [$Ht $HF $Hz $Hx $Hy]
  ipureintro; exact ⟨h.2.1, h.1, h.2.2⟩

theorem push (b t : GoSlice) (zs : List w64) (ht : t.cap = t.len) :
    ProductFrame b (iprop(stackExtension s b t ∗ F ∗ z ↦* zs)) t x y xs ys dx dy := by
  constructor
  · intro ts
    have h := covers_extension s b t _ ts (frame.borrow zs)
    unfold covers at *
    iintro ⟨⟨He, HF, Hz⟩, Ht, Hx, Hy⟩
    icases h $$ [$He $HF $Hz $Hx $Hy $Ht] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨He, ⟨HF, Hz, Hx, Hy⟩, Ht⟩
    iframe
  intro r rs ts hr
  iintro ⟨Hr, ⟨-, HF, Hz⟩, Ht, Hx, Hy⟩
  ihave %h := frame.fresh r rs zs hr $$ [$Hr $HF $Hz $Hx $Hy]
  ihave %ha := apart_prefix r t rs ts _ t.len hr ht $$ [$Hr $Ht]
  rw [← slice_slice_trivial (V := w64)] at ha
  ipureintro; exact ⟨h.1, h.2.1, ha⟩

theorem slice_left (i j : w64)
    (hi : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z j ∧ sint.Z j ≤ sint.Z x.len) :
    ProductFrame s (iprop(F ∗ slice.slice x w64 (W64 0) i ↦*{dx} xs.take (sint.nat i) ∗
      slice.slice x w64 j x.len ↦*{dx} xs.drop (sint.nat j))) z
      (slice.slice x w64 i j) y (subslice (sint.nat i) (sint.nat j) xs) ys dx dy := by
  have cut := ownSlice_slice (GF := GF) i j x dx xs hi
  constructor
  · intro zs
    have h := frame.borrow zs
    unfold covers at *
    iintro ⟨⟨HF, Hlo, Hhi⟩, Hz, Hmid, Hy⟩
    ihave Hx := cut.2 $$ [$Hlo $Hmid $Hhi]
    icases h $$ [$HF $Hz $Hx $Hy] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx, Hy⟩
    icases cut.1 $$ Hx with ⟨Hlo, Hmid, Hhi⟩
    iframe
  intro t ts zs ht
  iintro ⟨Ht, ⟨HF, Hlo, Hhi⟩, Hz, Hmid, Hy⟩
  ihave Hx := cut.2 $$ [$Hlo $Hmid $Hhi]
  ihave %wf := ownSlice_wf $$ Hx
  ihave %h := frame.fresh t ts zs ht $$ [$Ht $HF $Hz $Hx $Hy]
  ipureintro
  exact ⟨apart_slice t x i j (by omega) h.1, h.2⟩

theorem prefix_output (k : w64) (tail : List w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len) :
    ProductFrame s (iprop(F ∗ slice.slice z w64 k z.len ↦* tail))
      (slice.slice z w64 (W64 0) k) x y xs ys dx dy := by
  constructor
  · intro zs
    have h := frame.borrow (zs ++ tail)
    unfold covers at *
    iintro ⟨⟨HF, Htail⟩, Hz, Hx, Hy⟩
    ihave %lz := ownSlice_len $$ Hz
    have l : zs.length = sint.nat k := by rw [lz.1, (slice_prefix_len _ _).1]
    have cut := ownSlice_split_all (GF := GF) k z (DFrac.own 1) (zs ++ tail) hk
    rw [List.take_left' l, List.drop_left' l] at cut
    ihave Hz := cut.2 $$ [$Hz $Htail]
    icases h $$ [$HF $Hz $Hx $Hy] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx, Hy⟩
    icases cut.1 $$ Hz with ⟨Hz, Htail⟩
    iframe
  intro t ts zs ht
  iintro ⟨Ht, ⟨HF, Htail⟩, Hz, Hx, Hy⟩
  ihave %lz := ownSlice_len $$ Hz
  rw [(slice_prefix_len _ _).1] at lz
  ihave Hz := combine_words z k zs tail lz.1 hk $$ [$Hz $Htail]
  ihave %wf := ownSlice_wf $$ Hz
  ihave %h := frame.fresh t ts (zs ++ tail) ht $$ [$Ht $HF $Hz $Hx $Hy]
  ipureintro
  exact ⟨h.1, h.2.1, apart_slice t z _ _ (by word) h.2.2⟩

end ProductFrame

end Perennial.math.big
