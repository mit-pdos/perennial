/-
`strings.ToLower`'s spec.
-/
module

public import Perennial.Proof.strings.ToLowerDefs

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

/-- **`strings.ToLower(s)`**: the runes of `s`, each in lower case as Go's table `unicode.CaseRanges` gives it
(`unicode.toLower`) and encoded. For an ASCII string, `s` with each letter `A` to `Z` in lower case (`toLower_ascii`); a byte
that is not part of a valid sequence becomes `U+FFFD`. -/
abbrev strings.ToLower.spec : Prop :=
  ∀ (s : GoString),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (Val (@! ToLower)) (Val #s))
    {{ RET #(strings.mapRunes unicode.toLower s); True }}

end spec

end Perennial
