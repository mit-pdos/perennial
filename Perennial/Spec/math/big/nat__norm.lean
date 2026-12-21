/-
`math/big.nat.norm`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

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

/-- Find the normalized prefix using only read access, including for a
subslice of a larger operand whose spare capacity is in use elsewhere. -/
abbrev math.big.nat.norm.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac),
    {{ (s ↦*{dq} ws : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"norm")) (Val #()))
    {{ (r : GoSlice), RET #r; s ↦*{dq} ws ∗
        ⌜r = slice.slice s w64 (W64 0) r.len ∧ 0 ≤ sint.Z r.len ∧ sint.Z r.len ≤ sint.Z s.len ∧
          natNormalized (ws.take (sint.nat r.len)) ∧
          natValue (ws.take (sint.nat r.len)) = natValue ws⌝ }}

end spec

end Perennial
