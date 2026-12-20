/-
`math/big.same`'s spec.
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

/-- Test whether two nonempty slices have the same length and start address. -/
abbrev math.big.same.spec : Prop :=
  ∀ (x y : GoSlice),
    {{ (iprop(True) : IProp GF) }}
      (App (App (Val (@! same)) (Val #x)) (Val #y))
    {{ RET #(decide (x.len = y.len ∧ 0 < sint.Z x.len ∧ x.ptr = y.ptr)); True }}

end spec

end Perennial
