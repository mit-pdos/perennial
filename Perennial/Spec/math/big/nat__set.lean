/-
`math/big.nat.set`'s spec.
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
Copy a magnitude into the destination, retaining any separate source. -/
abbrev math.big.nat.set.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (x : GoSlice) (xs : List w64) (d : Option DFrac), sameInput d s x ws xs →
    ∀ recv : GoSlice, recv.ptr = s.ptr → recv.cap = s.cap →
    {{ (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ operand d x xs : IProp GF) }}
      (App (Val (recv @!! nat.ty @!! go!"set")) (Val #x))
    {{ (r : GoSlice), RET #r; r ↦* xs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing s r ∗ operand d x xs }}

end spec

end Perennial
