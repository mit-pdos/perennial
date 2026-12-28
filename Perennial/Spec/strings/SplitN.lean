/-
`strings.SplitN`'s spec.
-/
module

public import Perennial.Proof.strings.SplitNDefs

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

/-- `strings.SplitN(s, sep, n)`, for every `n` and every `sep` (`splitN s sep n`): the substrings of
`s` between the instances of `sep`, at most `n` for an `n > 0` (the last one is then the unsplit
remainder), all for an `n < 0`, in a new slice; for an empty `sep`, the UTF-8 sequences of `s`,
bounded the same way; for `n = 0`, the nil slice. -/
abbrev strings.SplitN.spec : Prop :=
  ∀ (s sep : GoString) (n : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (App (App (Val (@! SplitN)) (Val #s)) (Val #sep)) (Val #n))
    {{ (sl : GoSlice), RET #sl;
        sl ↦* splitN s sep (sint.Z n) ∗ ownSliceCap GoString sl (DFrac.own 1) ∗
        ⌜n = W64 0 → sl = slice.nil⌝ }}

end spec

end Perennial
