/-
`slices.symMergeCmpFunc`'s spec.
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

/-- `symMergeCmpFunc(data, a, m, b, cmp)` merges the sorted non-empty `data[a:m]` and `data[m:b]`,
stably: `data[a:b]` is sorted, and elements that compare equal keep their order. `cmp` implements
the strict weak order `R` on elements satisfying `D`, as those of `data` do. -/
abbrev slices.symMergeCmpFunc.spec : Prop :=
  ∀ {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
    [IntoValTyped (GF := GF) E Et] (R : E → E → Prop) [StrictWeakOrder R] (D : E → Prop)
    (data : GoSlice) (a m b : w64) (cmp : GoFunc) (xs : List E),
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗
        "Hxs" ∷ data ↦* xs ∗
        "#Hcmp" ∷ cmpImplementsOn R D cmp ∗
        "%HD" ∷ ⌜∀ x ∈ xs, D x⌝ ∗
        "%Hbound" ∷ ⌜0 ≤ sint.Z a ∧ sint.Z a < sint.Z m ∧ sint.Z m < sint.Z b ∧
          sint.Z b ≤ xs.length ∧ xs.length ≤ 2 ^ 62⌝ ∗
        "%Hleft" ∷ ⌜IsSortedSeg R xs (sint.nat a) (sint.nat m)⌝ ∗
        "%Hright" ∷ ⌜IsSortedSeg R xs (sint.nat m) (sint.nat b)⌝ }}
      (App (App (App (App (App (Val #(functions symMergeCmpFunc [Et])) (Val #data)) (Val #a))
        (Val #m)) (Val #b)) (Val #cmp))
    {{ (xs' : List E), RET #();
        "Hxs" ∷ data ↦* xs' ∗
        "%Hperm" ∷ ⌜xs ≡ₚ xs'⌝ ∗
        "%Hsorted" ∷ ⌜IsSortedSeg R xs' (sint.nat a) (sint.nat b)⌝ ∗
        "%Houtside" ∷ ⌜OutsideSame xs xs' (sint.nat a) (sint.nat b)⌝ ∗
        "%Hstable" ∷ ⌜StableSame R xs xs'⌝ }}

end spec

end Perennial
