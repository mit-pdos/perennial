/- Specification of `math/big.nat.probablyPrimeLucas`. -/
module

public import Perennial.Proof.math.big.LucasTest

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

/-- Run the extra strong Lucas test when the parameter search succeeds before the panic threshold. -/
abbrev math.big.nat.probablyPrimeLucas.spec : Prop :=
  math.big.lucasFor (GF := GF) (hG := hG) (fun _ => True)

end spec

end Perennial
