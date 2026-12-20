/-
`math/big.nat.bit`'s spec.
-/
module

public import Perennial.Proof.math.big.Bit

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

/-- Read the indexed bit of a magnitude, extending with zeros. -/
abbrev math.big.nat.bit.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac) (i : w64),
    {{ (s ↦*{dq} ws : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"bit")) (Val #i))
    {{ RET #(W64 (bitAt (natValue ws) i.toNat)); s ↦*{dq} ws }}

end spec

end Perennial
