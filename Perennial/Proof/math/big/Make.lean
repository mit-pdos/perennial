/-
Resizing a fully owned magnitude while retaining its original words on reallocation.
-/
module

public import Perennial.Spec.math.big.nat__make
public import Perennial.Proof.bytes.BufferBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem math.big.wp_make_owned (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG)) :
  ∀ (s : GoSlice) (ws : List w64) (n : w64),
    0 ≤ sint.Z n → (sint.Z n ≤ sint.Z s.cap ∨ sint.Z n + 4 < 2 ^ 63) →
    ∀ recv : GoSlice, recv.ptr = s.ptr → recv.cap = s.cap →
    {{ (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) : IProp GF) }}
      (App (Val (recv @!! nat.ty @!! go!"make")) (Val #n))
    {{ (r : GoSlice), RET #r;
      iprop(∃ vs : List w64, r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        (if sint.Z n ≤ sint.Z s.cap then iprop(True) else iprop(s ↦* ws)) ∗
        (if sint.Z n ≤ sint.Z s.cap then iprop(True) else ownSliceCap w64 s (DFrac.own 1)) ∗
        ⌜r.len = n ∧ (sint.Z n ≤ sint.Z s.cap →
          r = slice.slice s w64 (W64 0) n ∧ vs.take ws.length = ws.take (sint.nat n))⌝) }} := fun s ws n hn hb recv hp hc => by
  have he : slice.slice recv w64 (W64 0) n = slice.slice s w64 (W64 0) n := by
    unfold slice.slice sliceIndexRef; rw [hp, hc]
  iintro %Φ ⟨Hs, Hc⟩ HΦ
  wp_apply wp_make recv n hn (by rw [hc]; exact hb) as %r Hr
  rw [hc, he]
  by_cases h : sint.Z n ≤ sint.Z s.cap
  · simp only [ite_eq_left h]
    icases Hr with %hr
    subst r
    icases bytes.ownSlice_reslice s ws n ⟨hn, h⟩ $$ [$Hs $Hc] with ⟨%vs, Hr, Hrc, %hv⟩
    iapply HΦ
    iexists vs
    iframe
    ipureintro
    exact ⟨trivial, trivial, (slice_prefix_len (V := w64) s n).1, fun _ => ⟨rfl, hv⟩⟩
  simp only [ite_eq_right h]
  icases Hr with ⟨%vs, Hr, Hrc, %hr⟩
  iapply HΦ
  iexists vs
  iframe
  ipureintro
  exact ⟨hr, fun he => absurd he h⟩

end proof

end Perennial
