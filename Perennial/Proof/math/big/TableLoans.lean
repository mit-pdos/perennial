/- Splitting live table storage around the operands of a power computation. -/
module

public import Perennial.Proof.math.big.TableEntries

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem lendsBuffers.split {P Q R : IProp GF} {ts : List GoSlice} {i : Nat} (hi : i < ts.length)
    (lo : lendsBuffers P (ts.take i)) (mid : covers ts[i] Q)
    (hi' : lendsBuffers R (ts.drop (i+1))) :
    lendsBuffers (iprop(P ∗ Q ∗ R)) ts := by
  have h := lo.append ((lendsBuffers.single mid).append hi')
  rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop] at h
  exact h

theorem backing.lendFull (t r : GoSlice) (ws : List w64) (ht : t.cap = t.len) :
    covers t (iprop(backing t r ∗ wholeBuffer (GF := GF) r ↦* ws) : IProp GF) := by
  unfold covers backing wholeBuffer
  iintro ⟨(%he | ⟨%vs, Ht, Hc⟩), Hr⟩
  · have hs : slice.slice r w64 (W64 0) r.cap = t := by
      rw [he, (slice_prefix_len _ _).2, slice_slice_zero _ _ _ _ (by decide),
        ht, ← slice_slice_trivial (V := w64)]
    rw [hs]
    iexists ws; iframe Hr
    iintro Hr; iframe Hr; ileft; ipureintro; exact he
  iexists vs; iframe Ht
  iintro Ht; iframe Hr; iright; iexists vs; iframe

theorem backing.lendWords (t r : GoSlice) (ws : List w64) (ht : t.cap = t.len) :
    covers t (iprop(backing t r ∗ r ↦* ws ∗ ownSliceCap w64 r (DFrac.own 1)) : IProp GF) := by
  have h := wholeBuffer.backed (GF := GF) t r ws
  unfold wholeBuffer at h
  rw [ht, ← slice_slice_trivial (V := w64)] at h
  exact h

theorem lendsBuffers.read (p : Loc) (x m : Int) (n : Nat) (ts : List GoSlice) (i : Nat)
    (hi : i < ts.length) (r : GoSlice) (rs : List w64) (ht : ts[i].cap = ts[i].len) :
    lendsBuffers (iprop(entries p x m n 0 (ts.take i) ∗
      (backing ts[i] r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1)) ∗
      entries p x m n (i+1) (ts.drop (i+1))) : IProp GF) ts :=
  lendsBuffers.split hi (entries.lend _ _ _ _ _ _) (backing.lendWords _ _ _ ht)
    (entries.lend _ _ _ _ _ _)

theorem TableFrame.lend {s b t : GoSlice} {base vs : List w64} {A P : IProp GF} {ts : List GoSlice}
    (frame : TableFrame s b base A (t::ts)) (h : lendsBuffers P ts) :
    covers b (iprop(A ∗ t ↦* vs ∗ P)) := by
  have ht : covers t (iprop(t ↦* vs) : IProp GF) := by
    unfold covers; iintro H; iexists vs; iframe; iintro H; iframe
  exact ((lendsBuffers.single ht).append h) b A frame.cover

def tablePair (A : IProp GF) (t : GoSlice) (vs : List w64)
    (p : Loc) (x m : Int) (n i j : Nat) (ts : List GoSlice)
    (hi : i < ts.length) (hj : j < (ts.take i).length) (dst src : GoSlice) : IProp GF :=
  iprop(A ∗ t ↦* vs ∗ entries p x m n 0 ((ts.take i).take j) ∗
    backing (ts.take i)[j] src ∗ entries p x m n (j+1) ((ts.take i).drop (j+1)) ∗
    backing ts[i] dst ∗ entries p x m n (i+1) (ts.drop (i+1)))

theorem tablePair.cover {s b t : GoSlice} {base : List w64} {A : IProp GF} {ts : List GoSlice}
    (frame : TableFrame s b base A (t::ts)) (vs : List w64)
    (p : Loc) (x m : Int) (n i j : Nat) (hi : i < ts.length) (hj : j < (ts.take i).length)
    (dst src : GoSlice) (rs : List w64) (hd : ts[i].cap = ts[i].len)
    (hs : (ts.take i)[j].cap = (ts.take i)[j].len) (ws : List w64) :
    covers b (iprop(tablePair A t vs p x m n i j ts hi hj dst src ∗
      wholeBuffer (GF := GF) dst ↦* ws ∗ src ↦* rs ∗ ownSliceCap w64 src (DFrac.own 1))) := by
  have lo := lendsBuffers.read (GF := GF) p x m n (ts.take i) j hj src rs hs
  have mid := backing.lendFull (GF := GF) ts[i] dst ws hd
  have h := frame.lend (vs := vs) (lo.split hi mid (entries.lend p x m n (i+1) _))
  unfold covers tablePair at *
  iintro ⟨⟨HA, Ht, Hl, Hs, Hm, Hd, Hh⟩, Hdst, Hsrc, Hc⟩
  icases h $$ [$HA $Ht $Hl $Hs $Hsrc $Hc $Hm $Hd $Hdst $Hh] with ⟨%bs, Hb, Hclose⟩
  iexists bs; iframe Hb
  iintro Hb
  icases Hclose $$ Hb with ⟨HA, Ht, ⟨Hl, ⟨Hs, Hsrc, Hc⟩, Hm⟩, ⟨Hd, Hdst⟩, Hh⟩
  iframe

theorem covers.extra {b : GoSlice} {G : IProp GF} {s r : GoSlice} {ws rs : List w64}
    (hc : covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* ws ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1))))
    (x : GoSlice) (xs : List w64) (d : DFrac) :
    covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* ws ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
      x ↦*{d} xs ∗ ownSliceCap w64 x d)) := by
  unfold covers at *
  iintro ⟨HG, Hs, Hr, Hc, Hx, Hxc⟩
  icases hc $$ [$HG $Hs $Hr $Hc] with ⟨%bs, Hb, Hclose⟩
  iexists bs; iframe Hb
  iintro Hb
  icases Hclose $$ Hb with ⟨HG, Hs, Hr, Hc⟩
  iframe


def adjacent (A : IProp GF) (t : GoSlice) (vs : List w64) (p : Loc) (x m : Int)
    (i : Nat) (ts : List GoSlice) (hi : i < ts.length) (hj : i+1 < ts.length)
    (dst src : GoSlice) : IProp GF :=
  iprop(A ∗ t ↦* vs ∗ entries p x m i 0 (ts.take i) ∗ backing ts[i] src ∗
    backing ts[i+1] dst ∗ entries p x m i (i+2) (ts.drop (i+2)))

theorem adjacent.cover {s b t : GoSlice} {base : List w64} {A : IProp GF} {ts : List GoSlice}
    (frame : TableFrame s b base A (t::ts)) (vs : List w64) (p : Loc) (x m : Int)
    (i : Nat) (hi : i < ts.length) (hj : i+1 < ts.length)
    (dst src : GoSlice) (rs : List w64) (hd : ts[i+1].cap = ts[i+1].len)
    (hs : ts[i].cap = ts[i].len) (ws : List w64) :
    covers b (iprop(adjacent A t vs p x m i ts hi hj dst src ∗
      wholeBuffer (GF := GF) dst ↦* ws ∗ src ↦* rs ∗ ownSliceCap w64 src (DFrac.own 1))) := by
  have mid := backing.lendWords (GF := GF) ts[i] src rs hs
  have dst' := backing.lendFull (GF := GF) ts[i+1] dst ws hd
  have tail := (lendsBuffers.single dst').append (entries.lend p x m i (i+2) (ts.drop (i+2)))
  rw [List.singleton_append, ← List.drop_eq_getElem_cons hj] at tail
  have h := frame.lend (vs := vs)
    (lendsBuffers.split hi (entries.lend p x m i 0 _) mid tail)
  unfold covers adjacent at *
  iintro ⟨⟨HA, Ht, Hl, Hs, Hd, Hh⟩, Hdst, Hsrc, Hc⟩
  icases h $$ [$HA $Ht $Hl $Hs $Hsrc $Hc $Hd $Hdst $Hh] with ⟨%bs, Hb, Hclose⟩
  iexists bs; iframe Hb
  iintro Hb
  icases Hclose $$ Hb with ⟨HA, Ht, Hl, ⟨Hs, Hsrc, Hc⟩, ⟨Hd, Hdst⟩, Hh⟩
  iframe

theorem entries.pair (p : Loc) (x m : Int) (i : Nat) (ts : List GoSlice)
    (hi : i < ts.length) (hj : i+1 < ts.length) :
    entries (GF := GF) p x m (i+2) 0 ts =
      iprop(entries p x m i 0 (ts.take i) ∗ entry p x m (i+1) i ts[i] ∗
        entry p x m (i+2) (i+1) ts[i+1] ∗ entries p x m i (i+2) (ts.drop (i+2))) := by
  rw [entries.next p x m (i+1) ts hj, entries.next p x m i (ts.take (i+1)) (by simp; omega),
    entries_after _ _ _ i (i+2) _ (by omega), List.take_take, Nat.min_eq_left (by omega),
    List.getElem_take, List.drop_take, Nat.sub_self, List.take_zero]
  unfold entries
  rw [BigSepL.bigSepL_nil.to_eq]
  apply BiEntails.to_eq
  constructor
  · iintro ⟨⟨Hl, Ha, -⟩, Hb, Hh⟩; iframe
  iintro ⟨Hl, Ha, Hb, Hh⟩; iframe

end Perennial.math.big
