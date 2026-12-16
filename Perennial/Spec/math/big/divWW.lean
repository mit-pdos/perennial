/-
`math/big.divWW`'s spec.
-/
module

public import Perennial.Proof.math.big.Reciprocal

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

/-- Divide a double word using the reciprocal of its normalized divisor. -/
abbrev math.big.divWW.spec : Prop :=
  ∀ (x₁ x₀ y m : w64), uint.Z x₁ < uint.Z y → reciprocal y m →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big }}
      (App (App (App (App (Val (@! divWW)) (Val #x₁)) (Val #x₀)) (Val #y)) (Val #m))
    {{ (q r : w64), RET (PairV #q #r);
        ⌜uint.Z x₁ * 2^64 + uint.Z x₀ = uint.Z q * uint.Z y + uint.Z r ∧ uint.Z r < uint.Z y⌝ }}

end spec

end Perennial
