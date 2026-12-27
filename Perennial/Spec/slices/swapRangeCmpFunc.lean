/-
`slices.swapRangeCmpFunc`'s spec.
-/
module

public import Perennial.Proof.slices.SymMergeBasics

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

/-- `swapRangeCmpFunc(data, a, b, n, cmp)` exchanges the disjoint ranges `data[a:a+n]` and
`data[b:b+n]` (`cmp` is not called). -/
abbrev slices.swapRangeCmpFunc.spec : Prop :=
  ∀ {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
    [IntoValTyped (GF := GF) E Et] (data : GoSlice) (a b n : w64) (cmp : GoFunc) (xs : List E),
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗
        "Hxs" ∷ data ↦* xs ∗
        "%Hbound" ∷ ⌜0 ≤ sint.Z a ∧ 0 ≤ sint.Z n ∧ sint.Z a + sint.Z n ≤ sint.Z b ∧
          sint.Z b + sint.Z n ≤ xs.length ∧ xs.length ≤ 2 ^ 62⌝ }}
      (App (App (App (App (App (Val #(functions swapRangeCmpFunc [Et])) (Val #data)) (Val #a))
        (Val #b)) (Val #n)) (Val #cmp))
    {{ (xs' : List E), RET #();
        "Hxs" ∷ data ↦* xs' ∗
        "%Hswap" ∷ ⌜Reindexed (swapIdx (sint.nat a) (sint.nat b) (sint.nat n)) xs xs'⌝ }}

end spec

end Perennial
