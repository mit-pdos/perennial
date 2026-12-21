/- Moving between the three recursive multiplication calls of Karatsuba. -/
module

public import Perennial.Proof.math.big.ProductFrame

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

namespace ProductFrame

variable {s z x y : GoSlice} {F : IProp GF} {xs ys : List w64} {dx dy : DFrac}
variable (frame : ProductFrame s F z x y xs ys dx dy)
include frame

/-- Keep the middle term on the stack while computing the low and high
products, which both write into subranges of the original output. -/
theorem keep_middle (b t : GoSlice) (ts : List w64) :
    ProductFrame b (iprop(stackExtension s b t ∗ F ∗ t ↦* ts)) z x y xs ys dx dy := by
  constructor
  · intro zs
    have h := covers_extension s b t _ ts (frame.borrow zs)
    unfold covers at *
    iintro ⟨⟨He, HF, Ht⟩, Hz, Hx, Hy⟩
    icases h $$ [$He $HF $Hz $Hx $Hy $Ht] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨He, ⟨HF, Hz, Hx, Hy⟩, Ht⟩
    iframe
  intro r rs zs hr
  iintro ⟨Hr, ⟨-, HF, -⟩, Hz, Hx, Hy⟩
  iapply frame.fresh r rs zs hr $$ [$Hr $HF $Hz $Hx $Hy]

theorem suffix_output (k : w64) (lo : List w64)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len) (ll : lo.length = sint.nat k) :
    ProductFrame s (iprop(F ∗ slice.slice z w64 (W64 0) k ↦* lo))
      (slice.slice z w64 k z.len) x y xs ys dx dy := by
  constructor
  · intro zs
    have h := frame.borrow (lo ++ zs)
    unfold covers at *
    iintro ⟨⟨HF, Hlo⟩, Hz, Hx, Hy⟩
    have cut := ownSlice_split_all (GF := GF) k z (DFrac.own 1) (lo ++ zs) hk
    rw [List.take_left' ll, List.drop_left' ll] at cut
    ihave Hz := cut.2 $$ [$Hlo $Hz]
    icases h $$ [$HF $Hz $Hx $Hy] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx, Hy⟩
    icases cut.1 $$ Hz with ⟨Hlo, Hz⟩
    iframe
  intro r rs zs hr
  iintro ⟨Hr, ⟨HF, Hlo⟩, Hz, Hx, Hy⟩
  ihave Hz := combine_words z k lo zs ll hk $$ [$Hlo $Hz]
  ihave %wf := ownSlice_wf $$ Hz
  ihave %h := frame.fresh r rs (lo ++ zs) hr $$ [$Hr $HF $Hz $Hx $Hy]
  ipureintro
  exact ⟨h.1, h.2.1, apart_slice r z _ _ (by omega) h.2.2⟩

/-- The first recursive product uses the two halves of z as inputs and
the freshly allocated middle buffer as output. -/
theorem differences (b t : GoSlice) (k : w64) (lo hi : List w64)
    (ht : t.cap = t.len) (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len)
    (ll : lo.length = sint.nat k) :
    ProductFrame b (iprop(stackExtension s b t ∗ F ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys)) t
      (slice.slice z w64 (W64 0) k) (slice.slice z w64 k z.len)
      lo hi (DFrac.own 1) (DFrac.own 1) := by
  have cut := ownSlice_split_all (GF := GF) k z (DFrac.own 1) (lo ++ hi) hk
  rw [List.take_left' ll, List.drop_left' ll] at cut
  constructor
  · intro ts
    have h := covers_extension s b t _ ts (frame.borrow (lo ++ hi))
    unfold covers at *
    iintro ⟨⟨He, HF, Hx, Hy⟩, Ht, Hlo, Hhi⟩
    ihave Hz := cut.2 $$ [$Hlo $Hhi]
    icases h $$ [$He $HF $Hz $Hx $Hy $Ht] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨He, ⟨HF, Hz, Hx, Hy⟩, Ht⟩
    icases cut.1 $$ Hz with ⟨Hlo, Hhi⟩
    iframe
  intro r rs ts hr
  iintro ⟨Hr, ⟨-, HF, Hx, Hy⟩, Ht, Hlo, Hhi⟩
  ihave Hz := cut.2 $$ [$Hlo $Hhi]
  ihave %wf := ownSlice_wf $$ Hz
  ihave %h := frame.fresh r rs (lo ++ hi) hr $$ [$Hr $HF $Hz $Hx $Hy]
  ihave %ha := apart_prefix r t rs ts _ t.len hr ht $$ [$Hr $Ht]
  rw [← slice_slice_trivial (V := w64)] at ha
  ipureintro
  exact ⟨apart_slice r z _ _ (by word) h.2.2, apart_slice r z _ _ (by omega) h.2.2, ha⟩


theorem normalized_left (a : GoSlice)
    (ha : a = slice.slice x w64 (W64 0) a.len)
    (hb : 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z x.len) :
    ProductFrame s (iprop(F ∗ slice.slice x w64 a.len x.len ↦*{dx} xs.drop (sint.nat a.len)))
      z a y (xs.take (sint.nat a.len)) ys dx dy := by
  have cut := ownSlice_split_all (GF := GF) a.len x dx xs hb
  rw [← ha] at cut
  constructor
  · intro zs
    have h := frame.borrow zs
    unfold covers at *
    iintro ⟨⟨HF, Htail⟩, Hz, Ha, Hy⟩
    ihave Hx := cut.2 $$ [$Ha $Htail]
    icases h $$ [$HF $Hz $Hx $Hy] with ⟨%ws, Hs, Hclose⟩
    iexists ws; iframe Hs
    iintro Hs
    icases Hclose $$ Hs with ⟨HF, Hz, Hx, Hy⟩
    icases cut.1 $$ Hx with ⟨Ha, Htail⟩
    iframe
  intro r rs zs hr
  iintro ⟨Hr, ⟨HF, Htail⟩, Hz, Ha, Hy⟩
  ihave Hx := cut.2 $$ [$Ha $Htail]
  ihave %wf := ownSlice_wf $$ Hx
  ihave %h := frame.fresh r rs zs hr $$ [$Hr $HF $Hz $Hx $Hy]
  ipureintro
  exact ⟨by rw [ha]; exact apart_slice r x _ _ (by word) h.1, h.2⟩
end ProductFrame

end Perennial.math.big
