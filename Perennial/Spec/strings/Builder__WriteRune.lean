/-
`strings.Builder.WriteRune`'s spec.
-/
module

public import Perennial.Proof.strings.BuilderBasics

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

/-- `b.WriteRune(r)`: appends the UTF-8 encoding of `r`, `U+FFFD`'s if `r` is not a valid code point (`go.runeString`);
its length and no error. -/
abbrev strings.Builder.WriteRune.spec : Prop :=
  ∀ (l : Loc) (s : GoString) (r : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗ strings.ownBuilder (GF := GF) l s }}
      (App (Val (l @!! go.GoType.PointerType strings.Builder.ty @!! go!"WriteRune")) (Val #r))
    {{ RET (PairV #(W64 (go.runeString (sint.Z r)).length) #interface.nil);
        strings.ownBuilder l (s ++ go.runeString (sint.Z r)) }}

end spec

end Perennial
