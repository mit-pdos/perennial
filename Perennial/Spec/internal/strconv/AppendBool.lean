/-
`internal.strconv.AppendBool`'s spec.
-/
module

public import Perennial.Proof.internal.strconv.Base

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

/-- `internal.strconv.AppendBool(dst, b)`: `dst` with `"true"` or `"false"` after it; `dst` is owned with its capacity, and can be recovered from the result (as `wp_slice_append_undo`). -/
abbrev internal.strconv.AppendBool.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (b : Bool),
    {{ (dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) : IProp GF) }}
      (App (App (Val (@! AppendBool)) (Val #dst)) (Val #b))
    {{ (dst' : GoSlice), RET #dst';
        dst' ↦* (bs ++ (if b then go!"true" else go!"false" : List w8)) ∗
          ownSliceCap w8 dst' (DFrac.own 1) ∗
          (dst' ↦* (bs ++ (if b then go!"true" else go!"false" : List w8)) ∗
              ownSliceCap w8 dst' (DFrac.own 1) -∗
            dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1)) }}

end spec

end Perennial
