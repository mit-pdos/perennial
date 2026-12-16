/-
`unicode.isExcludingLatin`'s spec.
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

/-- `isExcludingLatin(rangeTab, r)` on a read-only table whose `R32` is empty, whose
`LatinOffset` `off` is at most the length of its `R16` `rs`, and whose ranges past `off` take
`is16`'s linear search (at most 18) and have non-zero strides: `exclLatin16 rs off r`. -/
abbrev unicode.isExcludingLatin.spec : Prop :=
  ∀ (tab : Loc) (r16 r32 : GoSlice) (off : w64) (rs : List unicode.Range16) (r : w32),
    {{ (tab ↦□ unicode.RangeTable.mk r16 r32 off ∗ r16 ↦*□ rs ∗
        ⌜r32.len = W64 0 ∧ 0 ≤ sint.Z off ∧ sint.Z off ≤ rs.length ∧
          (rs.drop (sint.nat off)).length ≤ 18 ∧ ∀ rg ∈ rs, rg.Stride' ≠ W16 0⌝ : IProp GF) }}
      (App (App (Val (@! isExcludingLatin)) (Val #tab)) (Val #r))
    {{ RET #(unicode.exclLatin16 rs (sint.nat off) r); True }}

end spec

end Perennial
