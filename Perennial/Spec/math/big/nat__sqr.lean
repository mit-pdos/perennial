/- Specification of `math/big.nat.sqr`. -/
module

public import Perennial.Proof.math.big.ProductInputs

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

/-- Square a magnitude, including in place. -/
abbrev math.big.nat.sqr.spec : Prop :=
  ∀ (p : Loc) (n : w64) (z x : GoSlice) (zs xs : List w64) (dx : Option DFrac),
    math.big.sameInput dx z x zs xs →
    math.big.magnitudeSqrAt (GF := GF) (hG := hG) p n z x zs xs dx

end spec

end Perennial
