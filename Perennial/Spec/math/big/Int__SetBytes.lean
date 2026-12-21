/-
`math/big.(*Int).SetBytes`'s spec.
-/
module

public import Perennial.Proof.math.big.Bytes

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

/-- Store the unsigned big-endian value of bs and preserve the input buffer. -/
abbrev math.big.Int.SetBytes.spec : Prop :=
  ∀ (p : Loc) (z : _root_.Int) (b : GoSlice) (bs : List w8) (dq : DFrac),
    {{ math.big.ownInt (GF := GF) p z ∗ b ↦*{dq} bs }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"SetBytes")) (Val #b))
    {{ RET #p; math.big.ownInt p (math.big.byteValue bs) ∗ b ↦*{dq} bs }}

end spec

end Perennial
