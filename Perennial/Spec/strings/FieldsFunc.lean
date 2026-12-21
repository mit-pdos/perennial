/-
`strings.FieldsFunc`'s spec.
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

/-- `strings.FieldsFunc(s, f)` for an `f` that computes the pure predicate `p` on every rune
(persistently, with no resources): the fields `fieldsFunc p s` of `s`, the substrings between its
runs of runes satisfying `p` (as a range loop decodes them), in a new slice. -/
abbrev strings.FieldsFunc.spec : Prop :=
  ∀ (s : GoString) (f : GoFunc) (p : w32 → Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
        □ (∀ r : w32, {{ True }} (App (Val #f) (Val #r)) {{ RET #(p r); True }}) }}
      (App (App (Val (@! FieldsFunc)) (Val #s)) (Val #f))
    {{ (sl : GoSlice), RET #sl;
        sl ↦* (fieldsFunc p s) ∗ ownSliceCap GoString sl (DFrac.own 1) }}

end spec

end Perennial
