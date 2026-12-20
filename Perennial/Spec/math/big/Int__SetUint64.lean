/-
`math/big.Int.SetUint64`'s spec.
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

/-- Replace the receiver with the exact value of the input and return the receiver. -/
abbrev math.big.Int.SetUint64.spec : Prop :=
  ∀ (p : Loc) (z : _root_.Int) (x : w64),
    {{ math.big.ownInt (GF := GF) p z }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"SetUint64")) (Val #x))
    {{ RET #p; math.big.ownInt p (uint.Z x) }}

end spec

end Perennial
