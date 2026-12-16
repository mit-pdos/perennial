/-
`math/big.nat.sticky`'s spec.
-/
module

public import Perennial.Proof.math.big.Truncation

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

/-- Return one iff at least one bit strictly below i is set. -/
abbrev math.big.nat.sticky.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac) (i : w64), natNormalized ws →
    {{ (s ↦*{dq} ws : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"sticky")) (Val #i))
    {{ RET #(W64 (if natValue ws % 2^i.toNat = 0 then 0 else 1)); s ↦*{dq} ws }}

end spec

end Perennial
