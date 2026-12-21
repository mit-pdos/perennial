/- Specification of `math/big.nat.mulRange`. -/
module

public import Perennial.Proof.math.big.RangeProduct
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

/-- Multiply an inclusive unsigned range. -/
abbrev math.big.nat.mulRange.spec : Prop :=
  ∀ (p : Loc) (n : w64) (z : GoSlice) (zs : List w64) (a b : w64),
    math.big.magnitudeRangeAt (GF := GF) (hG := hG) p n z zs a b

end spec

end Perennial
