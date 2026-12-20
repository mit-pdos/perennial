/- Specification of `math/big.nat.divRecursive`. -/
module

public import Perennial.Proof.math.big.RecursiveDivision
public import Perennial.Proof.math.big.Vector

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

/-- Recursive division in the caller's quotient and remainder buffers. -/
abbrev math.big.nat.divRecursive.spec : Prop :=
  math.big.recursiveDivision (GF := GF) (hG := hG)

end spec

end Perennial
