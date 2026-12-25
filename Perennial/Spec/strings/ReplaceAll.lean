/-
`strings.ReplaceAll`'s spec.
-/
module

public import Perennial.Proof.strings.ReplaceDefs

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

/-- **`strings.ReplaceAll(s, old, new)`** for a non-empty `old`: `s` with every non-overlapping
instance of `old` replaced by `new` (`strings.replaceN`; for one byte `a` by one byte `b`,
`strings.replaceN_byte_all`: the bytes of `s`, `b` for each `a`). Of an empty `old`, nothing is claimed,
as for `Replace`. (The bounds are `Replace`'s.) -/
abbrev strings.ReplaceAll.spec : Prop :=
  ∀ (s old new : GoString), old ≠ [] → s.length < 2 ^ 63 →
    (strings.replaceN old new (strings.countOcc s old) s).length < 2 ^ 61 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (App (App (Val (@! ReplaceAll)) (Val #s)) (Val #old)) (Val #new))
    {{ RET #(strings.replaceN old new (strings.countOcc s old) s); True }}

end spec

end Perennial
