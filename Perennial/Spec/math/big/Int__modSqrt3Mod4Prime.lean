/- Specification of `math/big.Int.modSqrt3Mod4Prime`. -/
module

public import Perennial.Proof.math.big.DirectRoots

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

/-- Compute the candidate root by raising the input to (p + 1) / 4. -/
abbrev math.big.Int.modSqrt3Mod4Prime.spec : Prop :=
  math.big.root3For (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
