/- Ownership of the powers used by exponentiation modulo a power of two. -/
module

public import Perennial.Proof.math.big.TableFrame

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def entry (p : Loc) (x m : Int) (n i : Nat) (t : GoSlice) : IProp GF :=
  iprop(∃ (r : GoSlice) (rs : List w64),
    arrayIndexRef GoSlice (i : Int) p ↦ r ∗ backing t r ∗ r ↦* rs ∗
    ownSliceCap w64 r (DFrac.own 1) ∗
    ⌜t.cap = t.len ∧ 0 ≤ sint.Z t.len ∧
      (i < n → natNormalized rs ∧ natValue rs = x^i % m)⌝)

def entries (p : Loc) (x m : Int) (n start : Nat) (ts : List GoSlice) : IProp GF :=
  iprop([∗list] i ↦ t ∈ ts, entry p x m n (start+i) t)

theorem entries_cons (p : Loc) (x m : Int) (n i : Nat) (t : GoSlice) (ts : List GoSlice) :
    entries (GF := GF) p x m n i (t::ts) =
      iprop(entry p x m n i t ∗ entries p x m n (i+1) ts) := by
  unfold entries
  rw [BigSepL.bigSepL_cons.to_eq, Nat.add_zero]
  congr 1
  apply BigSepL.bigSepL_eq
  intro j s _
  simp only [show i + (j+1) = i+1+j by omega]

theorem entries_append (p : Loc) (x m : Int) (n i : Nat) (ts us : List GoSlice) :
    entries (GF := GF) p x m n i (ts ++ us) =
      iprop(entries p x m n i ts ∗ entries p x m n (i+ts.length) us) := by
  unfold entries
  rw [BigSepL.bigSepL_append.to_eq]
  congr 1
  apply BigSepL.bigSepL_eq
  intro j s _
  simp only [show i + (j+ts.length) = i+ts.length+j by omega]

theorem entry.cover (p : Loc) (x m : Int) (n i : Nat) (t : GoSlice) :
    covers t (entry (GF := GF) p x m n i t) := by
  unfold covers entry
  iintro ⟨%r, %rs, Hp, Hb, Hr, Hc, %h⟩
  have hc := wholeBuffer.backed (GF := GF) t r rs
  unfold covers wholeBuffer at hc
  rw [h.1, ← slice_slice_trivial (V := w64)] at hc
  icases hc $$ [$Hb $Hr $Hc] with ⟨%ws, Ht, Hret⟩
  iexists ws; iframe Ht
  iintro Ht
  icases Hret $$ Ht with ⟨Hb, Hr, Hc⟩
  iexists r, rs; iframe; ipureintro; exact h

theorem entries.lend (p : Loc) (x m : Int) (n i : Nat) (ts : List GoSlice) :
    lendsBuffers (entries (GF := GF) p x m n i ts) ts := by
  induction ts generalizing i with
  | nil => apply lendsBuffers.empty
  | cons t ts ih =>
    rw [entries_cons]
    exact (lendsBuffers.single (entry.cover p x m n i t)).append (ih (i+1))

theorem entries.release (p : Loc) (x m : Int) (n i : Nat) (ts : List GoSlice) :
    entries (GF := GF) p x m n i ts ⊢ storage ts := by
  unfold entries storage
  apply BigSepL.bigSepL_mono
  intro j t _
  have hc := entry.cover (GF := GF) p x m n (i+j) t
  unfold covers at hc
  iintro H
  icases hc $$ H with ⟨%ws, Ht, -⟩
  iexists ws; iframe

theorem entries_before (p : Loc) (x m : Int) (n i : Nat) (ts : List GoSlice) (h : i + ts.length ≤ n) :
    entries (GF := GF) p x m (n+1) i ts = entries p x m n i ts := by
  unfold entries
  apply BigSepL.bigSepL_eq
  intro j t hj
  have := (List.getElem?_eq_some_iff.mp hj).choose
  unfold entry
  simp only [show i+j < n by omega, show i+j < n+1 by omega]

theorem entries_after (p : Loc) (x m : Int) (n i : Nat) (ts : List GoSlice) (h : n < i) :
    entries (GF := GF) p x m (n+1) i ts = entries p x m n i ts := by
  unfold entries
  apply BigSepL.bigSepL_eq
  intro j t _
  unfold entry
  simp only [show ¬ i+j < n by omega, show ¬ i+j < n+1 by omega]

theorem entries_empty (p : Loc) (x m : Int) (n i : Nat) :
    ⊢ entries (GF := GF) p x m n i [] := by
  unfold entries
  iapply BigSepL.bigSepL_nil.2; iempintro

theorem entries.allocate (p : Loc) (x m : Int) (ts : List GoSlice) (t : GoSlice)
    (ws : List w64) (ht : t.cap = t.len) :
    (entries p x m 0 0 ts ∗ arrayIndexRef GoSlice (ts.length : Int) p ↦ t ∗ t ↦* ws :
      IProp GF) ⊢ entries p x m 0 0 (ts ++ [t]) := by
  rw [entries_append, Nat.zero_add, entries_cons]
  iintro ⟨H, Hp, Ht⟩
  ihave %hw := ownSlice_wf $$ Ht
  iframe H
  isplitl [Hp Ht]
  · unfold entry
    iexists t, ws
    iframe
    isplitr
    · unfold backing; ileft; ipureintro; exact slice_slice_trivial (V := w64) _
    isplitr
    · iapply ownSliceCap_empty t ht.symm hw.1
    ipureintro; exact ⟨ht, hw.1, by omega⟩
  iapply entries_empty

theorem entries.cover {s b t : GoSlice} {base : List w64} {A : IProp GF} {ts : List GoSlice}
    (frame : TableFrame s b base A (t::ts)) (p : Loc) (x m : Int) (n : Nat) (ws : List w64) :
    covers b (iprop(A ∗ t ↦* ws ∗ entries p x m n 0 ts)) := by
  have ht : covers t (iprop(t ↦* ws) : IProp GF) := by
    unfold covers; iintro H; iexists ws; iframe; iintro H; iframe
  exact ((lendsBuffers.single ht).append (entries.lend p x m n 0 ts)) b A frame.cover


theorem entries.split (p : Loc) (x m : Int) (n i : Nat) (ts : List GoSlice) (hi : i < ts.length) :
    entries (GF := GF) p x m n 0 ts =
      iprop(entries p x m n 0 (ts.take i) ∗ entry p x m n i ts[i] ∗
        entries p x m n (i+1) (ts.drop (i+1))) := by
  conv => lhs; rw [← List.take_append_drop i ts, entries_append,
    List.length_take, Nat.min_eq_left (by omega), Nat.zero_add, List.drop_eq_getElem_cons hi,
    entries_cons]

theorem entries.next (p : Loc) (x m : Int) (i : Nat) (ts : List GoSlice) (hi : i < ts.length) :
    entries (GF := GF) p x m (i+1) 0 ts =
      iprop(entries p x m i 0 (ts.take i) ∗ entry p x m (i+1) i ts[i] ∗
        entries p x m i (i+1) (ts.drop (i+1))) := by
  rw [entries.split p x m (i+1) i ts hi, entries_before _ _ _ i 0 _ (by simp; omega),
    entries_after _ _ _ i (i+1) _ (by omega)]

theorem entry.write (p : Loc) (x m : Int) (i : Nat) (t r : GoSlice) (rs : List w64)
    (ht : t.cap = t.len) (hw : 0 ≤ sint.Z t.len)
    (hn : natNormalized rs) (hv : natValue rs = x^i % m) :
    (arrayIndexRef GoSlice (i : Int) p ↦ r ∗ backing t r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) :
      IProp GF) ⊢ entry p x m (i+1) i t := by
  unfold entry
  iintro ⟨Hp, Hb, Hr, Hc⟩
  iexists r, rs
  iframe
  ipureintro; exact ⟨ht, hw, fun _ => ⟨hn, hv⟩⟩

end Perennial.math.big
