/-
`unicode/utf8.AppendRune`'s spec.
-/
module

public import Perennial.Proof.unicode.utf8.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.utf8.Assumptions]

/-- `AppendRune(p, r)`: appends to `p` the UTF-8 encoding of `r`, `U+FFFD`'s if `r` is not a valid code point
(`go.runeString`, what Go's conversion `string(r)` gives). The elements of `p` are held at any fraction `dq` (`append` does not write them);
its capacity, which `append` may use, fully. With `dq` the full ownership, the old `p` can be recovered from the result (as
`wp_slice_append_undo`). -/
abbrev unicode.utf8.AppendRune.spec : Prop :=
  ∀ (p : GoSlice) (bs : List w8) (dq : DFrac) (r : w32),
    {{ isPkgInit (PROP := IProp GF) pkg_id.unicode.utf8 ∗ p ↦*{dq} bs ∗ ownSliceCap w8 p (DFrac.own 1) ∗ ⌜✓ dq⌝ }}
      (App (App (Val (@! AppendRune)) (Val #p)) (Val #r))
    {{ (p' : GoSlice), RET #p';
        p' ↦*{dq} (bs ++ go.runeString (sint.Z r)) ∗ ownSliceCap w8 p' (DFrac.own 1) ∗
          (⌜dq = DFrac.own 1⌝ ∗ p' ↦* (bs ++ go.runeString (sint.Z r)) ∗ ownSliceCap w8 p' (DFrac.own 1) -∗
            p ↦* bs ∗ ownSliceCap w8 p (DFrac.own 1)) }}

end spec

end Perennial
