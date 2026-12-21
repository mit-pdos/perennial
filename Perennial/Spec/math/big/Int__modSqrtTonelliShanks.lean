/- Specification of `math/big.Int.modSqrtTonelliShanks`. -/
module

public import Perennial.Proof.math.big.TonelliShanks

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

/-- Tonelli–Shanks for a nonzero quadratic residue reduced modulo p. -/
abbrev math.big.Int.modSqrtTonelliShanks.spec : Prop :=
  math.big.tonelliFor (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
