/-
`bytes.Map`'s spec.
-/
module

public import Perennial.Proof.bytes.Base
public import Perennial.Proof.strings.MapDefs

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

/-- **`bytes.Map(m, s)`**, for an `m` that computes the pure function `f` on every rune, using the caller's resources `R`
and giving them back (`True` for an `m` that needs none): a new slice of the runes of `s`, each mapped by `f` and encoded, the
bytes `strings.Map` returns for the string of `s`'s bytes (`strings.mapRunes f bs`). `f` maps no code point to a negative value:
Go's `Map` drops such a rune, which this spec does not cover. -/
abbrev bytes.Map.spec : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac) (m : GoFunc) (f : w32 → w32) (R : IProp GF),
    (∀ r, 0 ≤ sint.Z r → 0 ≤ sint.Z (f r)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ s ↦*{dq} bs ∗
        □ (∀ r : w32, {{ R }} (App (Val #m) (Val #r)) {{ RET #(f r); R }}) ∗ R }}
      (App (App (Val (@! bytes.Map)) (Val #m)) (Val #s))
    {{ (s' : GoSlice), RET #s'; s ↦*{dq} bs ∗ s' ↦* strings.mapRunes f bs ∗ ownSliceCap w8 s' (DFrac.own 1) ∗ R }}

end spec

end Perennial
