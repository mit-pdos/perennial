/-
`math/big.msb64`'s spec.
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

/-- `math/big.msb64(s)`: the most significant word of the magnitude `s` (`0` if empty). -/
abbrev math.big.msb64.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac),
    {{ (s ↦*{dq} ws : IProp GF) }}
      (App (Val (@! msb64)) (Val #s))
    {{ RET #((ws.getLast?).getD (W64 0)); s ↦*{dq} ws }}

end spec

end Perennial
