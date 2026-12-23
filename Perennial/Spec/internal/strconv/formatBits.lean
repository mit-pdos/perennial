/-
`internal.strconv.formatBits`'s spec.
-/
module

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
variable [package_sem : internal.strconv.Assumptions]

/-- `formatBits(dst, u, base, neg, append_)` of a base between 2 and 36 other than 10 (it panics
on any other base; its callers handle 10 apart): the digits of `u` in the base, or, if `neg`, `-`
and the digits of `-u` (`fmtBits`); appended to `dst` and returned as a slice (with an empty string) if
`append_` (`dst` can be recovered from it, as `wp_slice_append_undo`), else returned as a string (with a nil slice, `dst` not used). -/
abbrev internal.strconv.formatBits.spec : Prop :=
  ∀ (dst : GoSlice) (bs : List w8) (u base : w64) (neg append_ : Bool),
    2 ≤ sint.Z base → sint.Z base ≤ 36 → base ≠ W64 10 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv ∗
        (if append_ then dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) else True) }}
      (App (App (App (App (App (Val (@! formatBits)) (Val #dst)) (Val #u)) (Val #base))
        (Val #neg)) (Val #append_))
    {{ (d : GoSlice) (str : GoString), RET (PairV #d #str);
        if append_ then
          ⌜str = []⌝ ∗ d ↦* (bs ++ internal.strconv.fmtBits u base neg) ∗ ownSliceCap w8 d (DFrac.own 1) ∗
            (d ↦* (bs ++ internal.strconv.fmtBits u base neg) ∗ ownSliceCap w8 d (DFrac.own 1) -∗
              dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1))
        else ⌜d = slice.nil ∧ str = internal.strconv.fmtBits u base neg⌝ }}

end spec

end Perennial
