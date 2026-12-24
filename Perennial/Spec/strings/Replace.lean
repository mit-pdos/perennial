/-
`strings.Replace`'s spec.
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

/-- **`strings.Replace(s, old, new, n)`** for a non-empty `old`: `s` with its first `n`
non-overlapping instances of `old` replaced by `new` (`strings.replaceN`), all of them for a negative
`n`. An empty `old`, which matches before every rune and at the end, is another function
(it decodes `s`'s UTF-8), of which nothing is claimed. (The bounds: a string's length is an `int`, and
the result is written to a `Builder`, whose specs ask for this one.) -/
abbrev strings.Replace.spec : Prop :=
  ∀ (s old new : GoString) (n : w64), old ≠ [] → s.length < 2 ^ 63 →
    (strings.replaceN old new (if sint.Z n < 0 then strings.countOcc s old else sint.nat n) s).length
      < 2 ^ 61 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (App (App (App (Val (@! Replace)) (Val #s)) (Val #old)) (Val #new)) (Val #n))
    {{ RET #(strings.replaceN old new
        (if sint.Z n < 0 then strings.countOcc s old else sint.nat n) s); True }}

end spec

end Perennial
