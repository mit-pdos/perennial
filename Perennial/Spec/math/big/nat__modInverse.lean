/- Specification of `math/big.nat.modInverse`. -/
module

public import Perennial.Proof.math.big.MagnitudeInverse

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

/-- Canonical inverse for coprime positive magnitudes. -/
abbrev math.big.nat.modInverse.spec : Prop :=
  math.big.magnitudeInverseFor (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
