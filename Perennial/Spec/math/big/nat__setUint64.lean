/-
`math/big.nat.setUint64`'s spec.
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

/-- Store a single word in normalized form, using the empty magnitude for zero. -/
abbrev math.big.nat.setUint64.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (x : w64),
    {{ (s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"setUint64")) (Val #x))
    {{ (r : GoSlice), RET #r; r ↦* (if x = W64 0 then [] else [x]) ∗
        ownSliceCap w64 r (DFrac.own 1) ∗ math.big.backing s r }}

end spec

end Perennial
