/-
`strings.Map`'s spec.
-/
module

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
variable [package_sem : strings.Assumptions]

/-- **`strings.Map(m, s)`**, for an `m` that computes the pure function `f` on every rune, using the caller's resources `R`
and giving them back (`True` for an `m` that needs none): the runes of `s`, each mapped by `f` and encoded, `mapRunes f s`.
`f` maps no code point to a negative value: Go's `Map` drops such a rune, which this spec does not cover. The length of `s`
needs no bound: `Map` asks a `Builder` for `len(s) + 4` bytes, and a string is no longer than the address space. -/
abbrev strings.Map.spec : Prop :=
  ∀ (s : GoString) (m : GoFunc) (f : w32 → w32) (R : IProp GF), (∀ r, 0 ≤ sint.Z r → 0 ≤ sint.Z (f r)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        □ (∀ r : w32, {{ R }} (App (Val #m) (Val #r)) {{ RET #(f r); R }}) ∗ R }}
      (App (App (Val (@! strings.Map)) (Val #m)) (Val #s))
    {{ RET #(strings.mapRunes f s); R }}

end spec

end Perennial
