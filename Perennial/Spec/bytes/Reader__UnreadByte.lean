/-
`bytes.Reader.UnreadByte`'s spec.
-/
module

public import Perennial.Proof.bytes.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

/-- Move back one byte, leaving the reader unchanged on an invalid offset. -/
abbrev bytes.Reader.UnreadByte.spec : Prop :=
  ∀ (r : Loc) (s : GoSlice) (i prev : w64),
    {{ (r ↦ bytes.Reader.mk s i prev : IProp GF) }}
      (App (Val (r @!! go.GoType.PointerType bytes.Reader.ty @!! go!"UnreadByte")) (Val #()))
    {{ (err : GoInterface), RET #err;
        if sint.Z i ≤ 0 then iprop(r ↦ bytes.Reader.mk s i prev ∗ ⌜err ≠ interface.nil⌝)
        else iprop(r ↦ bytes.Reader.mk s (i - W64 1) (W64 (-1)) ∗ ⌜err = interface.nil⌝) }}

end spec

end Perennial
