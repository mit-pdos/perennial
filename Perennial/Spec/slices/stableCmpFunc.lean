/-
`slices.stableCmpFunc`'s spec.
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

/-- `stableCmpFunc(data, n, cmp)` sorts `data[0:n]` stably, for a `cmp` that implements the strict
weak order `R` on elements satisfying `D`, as those of `data` do. -/
abbrev slices.stableCmpFunc.spec : Prop :=
  ∀ {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
    [IntoValTyped (GF := GF) E Et] (R : E → E → Prop) [StrictWeakOrder R] (D : E → Prop)
    (data : GoSlice) (n : w64) (cmp : GoFunc) (xs : List E),
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗
        "Hxs" ∷ data ↦* xs ∗
        "#Hcmp" ∷ cmpImplementsOn R D cmp ∗
        "%HD" ∷ ⌜∀ x ∈ xs, D x⌝ ∗
        "%Hbound" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ xs.length ∧ xs.length ≤ 2 ^ 62⌝ }}
      (App (App (App (Val #(functions stableCmpFunc [Et])) (Val #data)) (Val #n)) (Val #cmp))
    {{ (xs' : List E), RET #();
        "Hxs" ∷ data ↦* xs' ∗
        "%Hperm" ∷ ⌜xs ≡ₚ xs'⌝ ∗
        "%Hsorted" ∷ ⌜IsSortedSeg R xs' 0 (sint.nat n)⌝ ∗
        "%Hstable" ∷ ⌜StableSame R xs xs'⌝ }}

end spec

end Perennial
