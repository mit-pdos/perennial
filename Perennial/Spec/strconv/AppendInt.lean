/-
`strconv.AppendInt`'s spec.
-/
module

public import Perennial.Proof.strconv.Base
public import Perennial.Proof.internal.strconv.FormatBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : strconv.Assumptions]

/-- `strconv.AppendInt(dst, i, base)` of a base between 2 and 36 (it panics on any other): `dst`
with the digits of `i` in the base, after a `-` if it is negative (`internal.strconv.fmtInt`)
appended; `dst` is owned with its capacity, and can be recovered from the result (as
`wp_slice_append_undo`). -/
abbrev strconv.AppendInt.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (i base : w64), 2 ≤ sint.Z base → sint.Z base ≤ 36 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗ dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (App (Val (@! AppendInt)) (Val #dst)) (Val #i)) (Val #base))
    {{ (dst' : GoSlice), RET #dst';
        dst' ↦* (bs ++ internal.strconv.fmtInt i base) ∗ ownSliceCap w8 dst' (DFrac.own 1) ∗
          (dst' ↦* (bs ++ internal.strconv.fmtInt i base) ∗ ownSliceCap w8 dst' (DFrac.own 1) -∗
            dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1)) }}

end spec

end Perennial
