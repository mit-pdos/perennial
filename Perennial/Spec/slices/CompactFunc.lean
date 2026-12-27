/-
`slices.CompactFunc`'s spec.
-/
module

public import Perennial.Proof.slices.CompactBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

/-- `f` answers `eqv x y` on every two elements `x`, `y` of `xs` (persistently, with no
resources): the premise of `CompactFunc` on its function argument. -/
def slices.eqFuncAnswers {V : Type} (eqv : V → V → Bool) (xs : List V) (f : GoFunc) :
    IProp GF :=
  iprop(□ ∀ (x y : V), ⌜x ∈ xs ∧ y ∈ xs⌝ -∗
    {{ True }} (App (App (Val #f) (Val #x)) (Val #y)) {{ (b : Bool), RET #b; ⌜b = eqv x y⌝ }})

instance slices.eqFuncAnswers_persistent {V : Type} (eqv : V → V → Bool) (xs : List V)
    (f : GoFunc) : Persistent (slices.eqFuncAnswers (GF := GF) eqv xs f) := by
  unfold slices.eqFuncAnswers; infer_instance

/-- `slices.CompactFunc(s, eq)`, for any slice type `S` of elements `Et`: `s` without each element
`x` that follows a `y` with `eq(x, y)`, moved to the front of `s`'s array and returned as a slice of
it; the elements of `s` past the result are zeroed. A nil `s` gives nil. -/
abbrev slices.CompactFunc.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {Et : go.GoType}
    [IntoValTyped (GF := GF) V Et] {S : go.GoType} [S ↓u go.SliceType Et]
    (s : GoSlice) (xs : List V) (f : GoFunc) (eqv : V → V → Bool),
    {{ s ↦* xs ∗ slices.eqFuncAnswers (GF := GF) eqv xs f }}
      (App (App (Val #(functions slices.CompactFunc [S, Et])) (Val #s)) (Val #f))
    {{ RET #(slice.mk s.ptr (W64 (slices.compactBy eqv xs).length) s.cap);
        s ↦* (slices.compactBy eqv xs ++
          List.replicate (xs.length - (slices.compactBy eqv xs).length) (zero_val V)) }}

end spec

end Perennial
