/-
`io.MultiWriter`'s spec.
-/
module

public import Perennial.Proof.io.Writer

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

/-- `io.MultiWriter(writers...)` of the arguments `args` (`sl`, read only): a fresh `*multiWriter`
`l` (as an `io.Writer`) that writes to the writers of the arguments, in order, those of a
`*multiWriter` in its place (`io.WriterArg.writers`). It holds a slice of its own: `sl` and the
`*multiWriter`s among the arguments are given back, and later changes to them do not reach it.
Written to with `io.multiWriter.Write.spec`. -/
abbrev io.MultiWriter.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (args : List io.WriterArg),
  {{ sl ↦*{dq} args.map io.WriterArg.iface ∗ [∗list] a ∈ args, a.own (GF := GF) }}
    (App (Val (@! io.MultiWriter)) (Val #sl))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType io.multiWriter.ty) #l);
      sl ↦*{dq} args.map io.WriterArg.iface ∗ ([∗list] a ∈ args, a.own) ∗
        io.ownMultiWriter l (DFrac.own 1) (args.flatMap io.WriterArg.writers) }}

end spec

end Perennial
