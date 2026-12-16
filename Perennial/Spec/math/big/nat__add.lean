/-
`math/big.nat.add`'s spec.
-/
module

public import Perennial.Proof.math.big.Backing

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- The receiver may have a different length from the owned slice s.
Add normalized magnitudes. Either input may be the receiver. -/
abbrev math.big.nat.add.spec : Prop :=
  ∀ (s x y : GoSlice) (ws xs ys : List w64) (dx dy : Option DFrac),
    sameInput dx s x ws xs → sameInput dy s y ws ys →
    natNormalized xs → natNormalized ys →
    ∀ recv : GoSlice, recv.ptr = s.ptr → recv.cap = s.cap →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
        operand dx x xs ∗ operand dy y ys }}
      (App (App (Val (recv @!! nat.ty @!! go!"add")) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ vs : List w64,
        r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing s r ∗ operand dx x xs ∗ operand dy y ys ∗
        ⌜natNormalized vs ∧ natValue vs = natValue xs + natValue ys⌝ }}

end spec

end Perennial
