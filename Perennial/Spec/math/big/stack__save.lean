/-
`math/big.stack.save`'s spec.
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

/-- Read the current scratch stack length. -/
abbrev math.big.stack.save.spec : Prop :=
  ∀ (p : Loc) (s : GoSlice),
    {{ (p ↦ stack.mk s : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"save")) (Val #()))
    {{ RET #s.len; p ↦ stack.mk s }}

end spec

end Perennial
