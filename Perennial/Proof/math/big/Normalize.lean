/-
Normalizing an owned magnitude transfers the discarded suffix to spare capacity.
-/
module

public import Perennial.Spec.math.big.nat__norm

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem math.big.wp_norm_owned (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
  ∀ (s : GoSlice) (ws : List w64),
    {{ (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"norm")) (Val #()))
    {{ (r : GoSlice), RET #r; ∃ vs : List w64,
        r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜r = slice.slice s w64 (W64 0) r.len ∧ vs = ws.take vs.length ∧
          natNormalized vs ∧ natValue vs = natValue ws⌝ }} := fun s ws => by
  iintro %Φ ⟨Hs, Hc⟩ HΦ
  ihave %hl := ownSlice_len $$ Hs
  wp_apply wp_norm s ws _ $$ Hs as %r ⟨Hs, %hr⟩
  icases ownSlice_slice_with_cap (W64 0) r.len s ws ⟨by decide, hr.2.1, hr.2.2.1⟩
    $$ [$Hs $Hc] with ⟨-, Hr, Hrc⟩
  simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero, ← hr.1]
  iapply HΦ
  iexists ws.take (sint.nat r.len)
  iframe
  ipureintro
  rw [List.length_take, Nat.min_eq_left (show sint.nat r.len ≤ ws.length by rw [hl.1]; word)]
  exact ⟨hr.1, rfl, hr.2.2.2⟩

end proof

end Perennial
