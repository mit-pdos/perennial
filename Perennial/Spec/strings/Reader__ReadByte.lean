/-
`strings.Reader.ReadByte`'s spec.
-/
module

public import Perennial.Proof.strings.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strings.Assumptions]

/-- Read one byte and advance the offset, or return io.EOF without advancing. -/
abbrev strings.Reader.ReadByte.spec : Prop :=
  ∀ (r : Loc) (s : GoString) (i prev : w64) (eof : GoInterface),
    0 ≤ sint.Z i →
    {{ (globalAddr io.EOF ↦□ eof ∗ r ↦ strings.Reader.mk s i prev : IProp GF) }}
      (App (Val (r @!! go.GoType.PointerType strings.Reader.ty @!! go!"ReadByte")) (Val #()))
    {{ (b : w8) (err : GoInterface), RET (PairV #b #err);
        if i.toNat < s.length then
          iprop(r ↦ strings.Reader.mk s (i + W64 1) (W64 (-1)) ∗
            ⌜s[i.toNat]? = some b ∧ err = interface.nil⌝)
        else iprop(r ↦ strings.Reader.mk s i (W64 (-1)) ∗ ⌜b = W8 0 ∧ err = eof⌝) }}

end spec

end Perennial
