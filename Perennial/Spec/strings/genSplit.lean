/-
`strings.genSplit`'s spec.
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

/-- `genSplit(s, sep, sepSave, n)`, for a `sepSave` between `0` and `len(sep)`: `splitPieces s sep sepSave n`,
in a new slice (the nil slice for `n = 0`). Each piece but the last includes `sepSave` bytes of the
instance of `sep` that ends it. The premise on the length of `s` excludes the overflow of the
code's `len(s)+1`. -/
abbrev strings.genSplit.spec : Prop :=
  ∀ (s sep : GoString) (sepSave n : w64),
  0 ≤ sint.Z sepSave → sint.Z sepSave ≤ sep.length →
  (n ≠ W64 0 → sep ≠ [] → s.length < 2 ^ 63 - 1) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (App (App (App (Val (@! genSplit)) (Val #s)) (Val #sep)) (Val #sepSave)) (Val #n))
    {{ (sl : GoSlice), RET #sl;
        sl ↦* splitPieces s sep (sint.nat sepSave) (sint.Z n) ∗ ownSliceCap GoString sl (DFrac.own 1) ∗
        ⌜n = W64 0 → sl = slice.nil⌝ }}

end spec

end Perennial
