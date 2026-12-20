/- Specification of `math/big.euclidUpdate`. -/
module

public import Perennial.Proof.math.big.EuclidUpdate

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

/-- Divide by a nonzero divisor and optionally update the Bézout coefficient. -/
abbrev math.big.euclidUpdate.spec : Prop :=
  math.big.euclideanStepFor (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
