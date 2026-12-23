/-
`strconv.AppendFloat`'s spec.
-/
module

public import Perennial.Proof.strconv.Base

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

/-- `strconv.AppendFloat(dst, x, 'f', -1, 64)`, for every `float64` `x` (given by its bits: NaN, the
infinities, zeros and denormals included): `dst` with some bytes `q` after it, owned with its
capacity; `dst` can be recovered from the result (as `wp_slice_append_undo`). Which bytes is not
stated. Only this call is covered: no other format, precision or bit size. -/
abbrev strconv.AppendFloat.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.strconv ∗ dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) }}
      (App (App (App (App (App (Val (@! AppendFloat)) (Val #dst)) (Val #x)) (Val #(W8 102)))
        (Val #(W64 (-1)))) (Val #(W64 64)))
    {{ (dst' : GoSlice), RET #dst';
        ∃ q : List w8, dst' ↦* (bs ++ q) ∗ ownSliceCap w8 dst' (DFrac.own 1) ∗
          (dst' ↦* (bs ++ q) ∗ ownSliceCap w8 dst' (DFrac.own 1) -∗
            dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1)) }}

end spec

end Perennial
