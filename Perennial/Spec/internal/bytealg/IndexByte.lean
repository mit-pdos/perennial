/-
`internal.bytealg.IndexByte`'s spec.
-/
module

public import Perennial.Proof.internal.bytealg.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.bytealg.Assumptions]

/-- `bytealg.IndexByte(b, c)`: the first index of `c` in `b`, or `-1`; `b` is only read. Translated
from its Go model (`goose/model/overlay/internal/bytealg/indexbyte.go`: on amd64 the function is
assembly). It reads no package variable, so it needs no initialized package. -/
abbrev internal.bytealg.IndexByte.spec : Prop :=
  ∀ (s : GoSlice) (dq : DFrac) (bs : List w8) (c : w8),
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (App (Val (@! IndexByte)) (Val #s)) (Val #c))
    {{ RET #(W64 (internal.bytealg.indexByte bs c)); s ↦*{dq} bs }}

end spec

end Perennial
