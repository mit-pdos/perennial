/-
`math/big.Int.MarshalJSON`'s spec.
-/
module

public import Perennial.Spec.math.big.nat__itoa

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

/-- Encode the decimal number, using JSON null for a nil receiver.
The magnitude fits in at most eight words. -/
abbrev math.big.Int.MarshalJSON.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int), x.natAbs < 2^512 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.optionalInt p x }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"MarshalJSON")) (Val #()))
    {{ (r : GoSlice), RET (PairV #r #interface.nil); math.big.optionalInt p x ∗
        r ↦* (if p = null then go!"null" else math.big.radixText 10 x) ∗ ownSliceCap w8 r (DFrac.own 1) }}

end spec

end Perennial
