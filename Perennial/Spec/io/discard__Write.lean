/-
`(discard).Write`'s spec.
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

/-- `io.Discard.Write(p)` (`discard{}`, `io.Discard`'s value): `len(p), nil`, whatever `p` is: it reads none of its bytes. -/
abbrev io.discard.Write.spec : Prop :=
  ∀ (p : GoSlice),
  {{ (True : IProp GF) }}
    (App (Val #(methods io.discard.ty go!"Write" #(io.discard.mk))) (Val #p))
  {{ RET (PairV #p.len #GoInterface.nil); True }}

end spec

end Perennial
