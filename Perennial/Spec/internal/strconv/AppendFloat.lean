/-
`internal.strconv.AppendFloat`'s spec.
-/
module

public import Perennial.Proof.internal.strconv.FtoaBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- `AppendFloat(dst, x, 'f', -1, 64)`, for every `float64` `x` (given by its bits: NaN, the
infinities, zeros and denormals included): `dst` with some bytes after it (`appendedTo`; which ones
is not stated). (Other formats, precisions and bit sizes are not covered.) -/
abbrev internal.strconv.AppendFloat.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv ∗ dst ↦* bs ∗
      ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (App (App (App (Val (@! AppendFloat)) (Val #dst)) (Val #x)) (Val #(W8 102)))
        (Val #(W64 (-1)))) (Val #(W64 64)))
    {{ (dst' : GoSlice), RET #dst'; appendedTo dst bs dst' }}

end spec

end Perennial
