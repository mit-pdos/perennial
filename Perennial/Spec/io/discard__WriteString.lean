/-
`(discard).WriteString`'s spec.
-/
module

public import Perennial.Proof.io.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : io.Assumptions]

/-- `io.Discard.WriteString(s)` (`discard{}`, `io.Discard`'s value): `len(s), nil`. -/
abbrev io.discard.WriteString.spec : Prop :=
  ∀ (s : GoString),
  {{ (True : IProp GF) }}
    (App (Val #(methods io.discard.ty go!"WriteString" #(io.discard.mk))) (Val #s))
  {{ RET (PairV #(W64 (s.length : Int)) #GoInterface.nil); True }}

end spec

end Perennial
