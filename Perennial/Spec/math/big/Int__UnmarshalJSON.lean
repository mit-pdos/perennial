/- Specification of `math/big.Int.UnmarshalJSON`. -/
module

public import Perennial.Proof.math.big.ScanInteger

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

/-- JSON null preserves the receiver. Other inputs go through UnmarshalText. -/
abbrev math.big.Int.UnmarshalJSON.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (s : GoSlice) (bs : List w8) (dq : DFrac),
    math.big.ordinaryRadix (math.big.parseNumber 0 bs).base →
    let value := if bs = go!"null" then some x else math.big.parseInt 0 bs
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p x ∗ s ↦*{dq} bs }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"UnmarshalJSON")) (Val #s))
    {{ (err : GoInterface), RET #err;
        math.big.parseState p value ∗ s ↦*{dq} bs ∗ ⌜err = interface.nil ↔ value.isSome⌝ }}

end spec

end Perennial
