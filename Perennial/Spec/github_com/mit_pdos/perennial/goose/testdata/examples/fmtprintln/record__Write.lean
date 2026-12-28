/-
`github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.Write`'s spec.
-/
module

public import Perennial.Proof.github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.Assumptions]

/-- `r.Write(b)` records a copy of the bytes `bs` of `b`, which it gives back, and returns
`len(b), nil`. -/
abbrev github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.Write.spec : Prop :=
  ∀ (r : Loc) (x : github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record) (sl : GoSlice) (bs : GoString),
    {{ (r ↦ x : IProp GF) ∗ sl ↦* bs }}
      (App (Val (r @!! go.GoType.PointerType github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.ty @!! go!"Write")) (Val #sl))
    {{ RET (PairV #(W64 (bs.length : Int)) #interface.nil);
        r ↦ (github_com.mit_pdos.perennial.goose.testdata.examples.fmtprintln.record.mk bs) ∗ sl ↦* bs }}

end spec

end Perennial
