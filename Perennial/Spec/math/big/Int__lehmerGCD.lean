/- Specification of `math/big.Int.lehmerGCD`. -/
module

public import Perennial.Proof.math.big.LehmerGcd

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

/-- Extended GCD of two nonzero integers. -/
abbrev math.big.Int.lehmerGCD.spec : Prop :=
  math.big.lehmerGcdFor (GF := GF) (hG := hG) (fun _ => True)

/-- Read shares of the two inputs. The receiver and any coefficient outputs remain exclusive. -/
abbrev math.big.Int.lehmerGCD.fracSpec (da db : DFrac) : Prop :=
  math.big.lehmerGcdFor (GF := GF) (hG := hG) (fun _ => True) da db

end spec

end Perennial
