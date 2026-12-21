/-
`math/big.Int.AppendText`'s spec.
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

/-- Append the signed decimal representation to the supplied buffer.
The magnitude fits in at most eight words. -/
abbrev math.big.Int.AppendText.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int), x.natAbs < 2^512 →
    ∀ (buf : GoSlice) (bs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.optionalInt p x ∗
        buf ↦* bs ∗ ownSliceCap w8 buf (DFrac.own 1) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"AppendText")) (Val #buf))
    {{ (r : GoSlice), RET (PairV #r #interface.nil); math.big.optionalInt p x ∗
        r ↦* (bs ++ math.big.receiverText p x 10) ∗ ownSliceCap w8 r (DFrac.own 1) }}

end spec

end Perennial
