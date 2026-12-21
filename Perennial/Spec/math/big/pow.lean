/-
`math/big.pow`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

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

/-- Word exponentiation wraps modulo 2^64 and treats a negative exponent as zero. -/
abbrev math.big.pow.spec : Prop :=
  ∀ x n : w64,
    {{ (True : IProp GF) }}
      (App (App (Val (@! pow)) (Val #x)) (Val #n))
    {{ RET #(x^(sint.nat n)); True }}

end spec

end Perennial
