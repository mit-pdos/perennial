/- Reversibly lend a magnitude's entire allocation, including spare capacity. -/
module

public import Perennial.Proof.math.big.LendStack

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def wholeBuffer (s : GoSlice) := slice.slice s w64 (W64 0) s.cap

theorem wholeBuffer.borrow (s : GoSlice) (ws : List w64) :
    covers (wholeBuffer (GF := GF) s) (iprop(s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1)) : IProp GF) := by
  unfold covers wholeBuffer
  iintro ⟨Hs, Hc⟩
  ihave %hw := ownSlice_wf $$ Hs
  ihave %hl := ownSlice_len $$ Hs
  icases bytes.ownSlice_reslice s ws s.cap ⟨by omega, by omega⟩ $$ [$Hs $Hc]
    with ⟨%vs, Hv, Hvc, %hv⟩
  iexists vs; iframe Hv
  iintro Hv
  icases ownSlice_slice_with_cap (W64 0) s.len _ vs
      ⟨by decide, by word, by rw [(slice_prefix_len _ _).1]; omega⟩
      $$ [$Hv $Hvc] with ⟨-, Hs, Hc⟩
  rw [List.take_of_length_le (show ws.length ≤ sint.nat s.cap by word)] at hv
  have he : slice.slice (slice.slice s w64 (W64 0) s.cap) w64 (W64 0) s.len = s := by
    rw [slice_slice_zero _ _ _ _ (by decide), ← slice_slice_trivial (V := w64)]
  simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero, ← hl.1, hv,
    he]
  iframe

theorem wholeBuffer.backed (s r : GoSlice) (rs : List w64) :
    covers (wholeBuffer (GF := GF) s) (iprop(backing s r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1)) : IProp GF) := by
  unfold covers
  iintro ⟨Hb, Hr, Hc⟩
  iunfold backing at Hb
  icases Hb with (%he | ⟨%ws, Hs, Hsc⟩)
  · have hb := wholeBuffer.borrow (GF := GF) r rs
    have heq : wholeBuffer (GF := GF) r = wholeBuffer (GF := GF) s := by
      unfold wholeBuffer
      rw [he, (slice_prefix_len _ _).2, slice_slice_zero _ _ _ _ (by decide)]
    unfold covers at hb
    rw [← heq]
    icases hb $$ [$Hr $Hc] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    isplitr
    · unfold backing; ileft; ipureintro; exact he
    iapply Hclose; iframe
  have hb := wholeBuffer.borrow (GF := GF) s ws
  unfold covers at hb
  icases hb $$ [$Hs $Hsc] with ⟨%vs, Hs, Hclose⟩
  iexists vs; iframe Hs
  iintro Hs
  iframe Hr Hc
  unfold backing
  iright; iexists ws; iapply Hclose; iframe

theorem squareLoan.after (p : Loc) (b : GoSlice) (G : IProp GF) (s x : GoSlice)
    (xs : List w64) (d : DFrac)
    (h : ∀ ws : List w64, covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* ws ∗
      x ↦*{d} xs ∗ ownSliceCap w64 x d))) :
    squareLoan p (iprop(stackAfter p b ∗ G)) s x xs (some d) := by
  intro recv t he
  apply lendStack.after
  · exact squareLoan.owned p b.len s x xs (some d) recv t he
  rw [he (by simp)]
  simp only [Option.getD]
  constructor
  · intro ts
    have ht := wholeBuffer.backed (GF := GF) s t ts
    unfold covers at *
    iintro ⟨⟨HG, Hb, Htc, Hxc⟩, Ht, Hx⟩
    icases ht $$ [$Hb $Ht $Htc] with ⟨%ws, Hs, Hret⟩
    icases h ws $$ [$HG $Hs $Hx $Hxc] with ⟨%bs, Hb, Hclose⟩
    iexists bs; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨HG, Hs, Hx, Hxc⟩
    icases Hret $$ Hs with ⟨Hb, Ht, Htc⟩
    iframe
  intro z zs ts hz
  iintro ⟨Hz, ⟨-, -, Htc, -⟩, Ht, -⟩
  iapply apart_scratch z t zs ts _ hz $$ [$Hz $Ht $Htc]

theorem productLoan.after (p : Loc) (b : GoSlice) (G : IProp GF) (s x y : GoSlice)
    (xs ys : List w64) (d e : DFrac)
    (h : ∀ ws : List w64, covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* ws ∗
      x ↦*{d} xs ∗ ownSliceCap w64 x d ∗ y ↦*{e} ys ∗ ownSliceCap w64 y e))) :
    productLoan p (iprop(stackAfter p b ∗ G)) s x y xs ys (some d) (some e) := by
  intro recv t dx dy he
  apply lendStack.after
  · exact productLoan.owned p b.len s x y xs ys (some d) (some e) recv t dx dy he
  obtain ⟨rfl, rfl, rfl⟩ := he (by simp) (by simp)
  constructor
  · intro ts
    have ht := wholeBuffer.backed (GF := GF) recv t ts
    unfold covers at *
    iintro ⟨⟨HG, Hb, Htc, Hxc, Hyc⟩, Ht, Hx, Hy⟩
    icases ht $$ [$Hb $Ht $Htc] with ⟨%ws, Hs, Hret⟩
    icases h ws $$ [$HG $Hs $Hx $Hxc $Hy $Hyc] with ⟨%bs, Hb, Hclose⟩
    iexists bs; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨HG, Hs, Hx, Hxc, Hy, Hyc⟩
    icases Hret $$ Hs with ⟨Hb, Ht, Htc⟩
    iframe
  intro z zs ts hz
  iintro ⟨Hz, ⟨-, -, Htc, Hxc, Hyc⟩, Ht, Hx, Hy⟩
  ihave %ax := apart_scratch z x zs xs dx hz $$ [$Hz $Hx $Hxc]
  ihave %ay := apart_scratch z y zs ys dy hz $$ [$Hz $Hy $Hyc]
  ihave %at' := apart_scratch z t zs ts _ hz $$ [$Hz $Ht $Htc]
  ipureintro
  exact ⟨ax, ay, at'⟩

end Perennial.math.big
