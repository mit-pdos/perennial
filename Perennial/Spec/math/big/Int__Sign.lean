/-
`math/big.(*Int).Sign`'s spec.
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

/-- `(*Int).Sign` of a `big.Int` holding `z` returns its sign and preserves `z`. -/
abbrev math.big.Int.Sign.fracSpec (dq : DFrac) : Prop :=
  ∀ (p : Loc) (z : _root_.Int),
    {{ math.big.ownInt (GF := GF) p z dq }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Sign")) (Val #()))
    {{ RET #(W64 z.sign); math.big.ownInt p z dq }}

abbrev math.big.Int.Sign.spec : Prop :=
  math.big.Int.Sign.fracSpec (GF := GF) (hG := hG) (.own 1)

end spec

end Perennial
