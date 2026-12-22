/-
`strings.explode`'s spec.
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

/-- `explode(s, n)`: `explodePieces s n`, the UTF-8 sequences of `s`, at most `n` pieces for an `n ≥ 0`
(the last one is then the remainder), in a new slice. -/
abbrev strings.explode.spec : Prop :=
  ∀ (s : GoString) (n : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strings }}
      (App (App (Val (@! explode)) (Val #s)) (Val #n))
    {{ (sl : GoSlice), RET #sl;
        sl ↦* explodePieces s (sint.Z n) ∗ ownSliceCap GoString sl (DFrac.own 1) }}

end spec

end Perennial
