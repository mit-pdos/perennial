/-
`math/big.(*Int).GobEncode`'s spec.
-/
module

public import Perennial.Proof.math.big.Gob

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

/-- Encode the sign and magnitude, returning a nil slice for a nil receiver. -/
abbrev math.big.Int.GobEncode.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int),
    {{ (if p = null then iprop(True) else math.big.ownInt p x : IProp GF) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"GobEncode")) (Val #()))
    {{ (b : GoSlice), RET (PairV #b #interface.nil);
        if p = null then iprop(⌜b = slice.nil⌝)
        else iprop(math.big.ownInt p x ∗ ∃ bs : List w8,
          b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗ ⌜math.big.gobEncoding x bs⌝) }}

end spec

end Perennial
