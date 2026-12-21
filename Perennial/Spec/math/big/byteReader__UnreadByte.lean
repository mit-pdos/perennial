/-
The specification of `math/big.byteReader.UnreadByte`.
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

/-- Delegate to the embedded ScanState, preserving its result. -/
abbrev math.big.byteReader.UnreadByte.spec : Prop :=
  ∀ (r : GoInterfaceOk) (P : IProp GF) (Q : GoInterface → IProp GF),
    {{ P }}
      (App (Val #(methods r.ty go!"UnreadRune" r.v)) (Val #()))
    {{ (err : GoInterface), RET #err; Q err }} →
    {{ P }}
      (App (Val (math.big.byteReader.mk (interface.ok r) @!! math.big.byteReader.ty @!! go!"UnreadByte")) (Val #()))
    {{ (err : GoInterface), RET #err; Q err }}

end spec

end Perennial
