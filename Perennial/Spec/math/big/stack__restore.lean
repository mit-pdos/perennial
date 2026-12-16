/-
`math/big.stack.restore`'s spec.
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

/-- Release the suffix above a saved stack length. -/
abbrev math.big.stack.restore.spec : Prop :=
  ∀ (p : Loc) (s : GoSlice) (k : w64), 0 ≤ sint.Z k → sint.Z k ≤ sint.Z s.len → sint.Z s.len ≤ sint.Z s.cap →
    {{ (p ↦ stack.mk s : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"restore")) (Val #k))
    {{ RET #(); p ↦ stack.mk (slice.slice s w64 (W64 0) k) }}

end spec

end Perennial
