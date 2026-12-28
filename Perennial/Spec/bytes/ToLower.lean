/-
`bytes.ToLower`'s spec.
-/
module

public import Perennial.Proof.bytes.Base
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
variable [package_sem : bytes.Assumptions]

/-- **`bytes.ToLower(s)`**: a new slice of the runes of `s`, each in lower case as Go's table `unicode.CaseRanges` gives it
(`unicode.toLower`) and encoded: the bytes `strings.ToLower` returns for the string of `s`'s bytes. For ASCII bytes, those of
`s` with each letter `A` to `Z` in lower case (`strings.toLower_ascii`); a byte that is not part of a valid sequence becomes
`U+FFFD`. -/
abbrev bytes.ToLower.spec : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ s ↦*{dq} bs }}
      (App (Val (@! ToLower)) (Val #s))
    {{ (s' : GoSlice), RET #s'; s ↦*{dq} bs ∗ s' ↦* strings.mapRunes unicode.toLower bs ∗
        ownSliceCap w8 s' (DFrac.own 1) }}

end spec

end Perennial
