/- Specification of `math/big.nat.mul`. -/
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

/-- Multiply magnitudes, allowing either input to be the destination. -/
abbrev math.big.nat.mul.spec : Prop :=
  ∀ (p : Loc) (n : w64) (z x y : GoSlice) (zs xs ys : List w64) (dx dy : Option DFrac),
    math.big.sameInput dx z x zs xs → math.big.sameInput dy z y zs ys →
    math.big.magnitudeMulAt (GF := GF) (hG := hG) p n z x y zs xs ys dx dy

end spec

end Perennial
