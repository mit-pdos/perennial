/-
`unicode.is16`'s spec.
-/
module

public import Perennial.Proof.unicode.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.Assumptions]

/-- `is16(ranges, r)` on a read-only slice of ranges with non-zero strides, when it takes its
linear search (at most `linearMax` = 18 ranges, or `r` in Latin-1): `lin16 ranges r`, whether the
first range that does not end below `r` holds `r` on its stride. The binary search over longer
slices is not covered. -/
abbrev unicode.is16.spec : Prop :=
  ∀ (sl : GoSlice) (rs : List unicode.Range16) (r : w16),
    {{ (sl ↦*□ rs ∗ ⌜(rs.length ≤ 18 ∨ uint.Z r ≤ 255) ∧ ∀ rg ∈ rs, rg.Stride' ≠ W16 0⌝ : IProp GF) }}
      (App (App (Val (@! is16)) (Val #sl)) (Val #r))
    {{ RET #(unicode.lin16 rs r); True }}

end spec

end Perennial
