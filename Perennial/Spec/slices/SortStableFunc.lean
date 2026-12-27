/-
`slices.SortStableFunc`'s spec.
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

/-- `SortStableFunc(data, cmp)` permutes `data` into an order sorted by `cmp`, keeping the order of
elements that compare equal (`StableSame`):
* for a `cmp` that implements the strict weak order `R` on every value of `E` (`cmpImplements`, as
  in `SortFunc.spec`);
* for a `cmp` that implements it on values satisfying `D` (`cmpImplementsOn`), if every element of
  `data` does. -/
abbrev slices.SortStableFunc.spec : Prop :=
  (∀ {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
    [IntoValTyped (GF := GF) E Et] (R : E → E → Prop) {S : go.GoType} [S ↓u go.SliceType Et]
    (data : GoSlice) (cmp_code : GoFunc) (xs : List E) (SWO : StrictWeakOrder R),
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗
        "Hxs" ∷ data ↦* xs ∗
        "%Hlength_bound" ∷ ⌜xs.length ≤ 2 ^ 62⌝ ∗
        "#Hcmp" ∷ cmpImplements R cmp_code }}
      (App (App (Val #(functions SortStableFunc [S, Et])) (Val #data)) (Val #cmp_code))
    {{ (xs' : List E), RET #();
        "Hxs" ∷ data ↦* xs' ∗
        "%Hperm" ∷ ⌜xs ≡ₚ xs'⌝ ∗
        "%Hsorted" ∷ ⌜∀ (i j : Nat) (xi xj : E), xs'[i]? = some xi → xs'[j]? = some xj →
          i < j → ¬ R xj xi⌝ ∗
        "%Hstable" ∷ ⌜StableSame R xs xs'⌝ }}) ∧
  (∀ {E : Type} [ZeroVal E] [TypedPointsto (GF := GF) E] {Et : go.GoType}
    [IntoValTyped (GF := GF) E Et] (R : E → E → Prop) (D : E → Prop) {S : go.GoType}
    [S ↓u go.SliceType Et] (data : GoSlice) (cmp_code : GoFunc) (xs : List E)
    (SWO : StrictWeakOrder R),
    {{ isPkgInit (PROP := IProp GF) pkg_id.slices ∗
        "Hxs" ∷ data ↦* xs ∗
        "%Hlength_bound" ∷ ⌜xs.length ≤ 2 ^ 62⌝ ∗
        "#Hcmp" ∷ cmpImplementsOn R D cmp_code ∗
        "%HD" ∷ ⌜∀ x ∈ xs, D x⌝ }}
      (App (App (Val #(functions SortStableFunc [S, Et])) (Val #data)) (Val #cmp_code))
    {{ (xs' : List E), RET #();
        "Hxs" ∷ data ↦* xs' ∗
        "%Hperm" ∷ ⌜xs ≡ₚ xs'⌝ ∗
        "%Hsorted" ∷ ⌜∀ (i j : Nat) (xi xj : E), xs'[i]? = some xi → xs'[j]? = some xj →
          i < j → ¬ R xj xi⌝ ∗
        "%Hstable" ∷ ⌜StableSame R xs xs'⌝ }})

end spec

end Perennial
