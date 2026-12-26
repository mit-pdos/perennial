/-
`slices.Compact`'s spec.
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

/-- `==` at type `Et` answers `eqv x y` on every two elements `x`, `y` of `xs`, and does not
panic. For a type whose `==` is equality of values `eqv x y := decide (x = y)`; for `float64` it is
IEEE equality; for an interface type it says that the elements' dynamic types are comparable. -/
def slices.equalsAnswers {V : Type} (Et : go.GoType) (eqv : V → V → Bool) (xs : List V) :
    IProp GF :=
  iprop(□ ∀ (x y : V), ⌜x ∈ xs ∧ y ∈ xs⌝ -∗
    {{ True }}
      (App (Val (GoInstruction (GoOp GoEquals Et))) (Val (PairV #x #y)))
    {{ (b : Bool), RET #b; ⌜b = eqv x y⌝ }})

instance slices.equalsAnswers_persistent {V : Type} (Et : go.GoType) (eqv : V → V → Bool)
    (xs : List V) : Persistent (slices.equalsAnswers (GF := GF) Et eqv xs) := by
  unfold slices.equalsAnswers; infer_instance

/-- `slices.Compact(s)`, for any slice type `S` of elements `Et`: `s` without each element equal to
the one before it, moved to the front of `s`'s array and returned as a slice of it; the elements of
`s` past the result are zeroed. A nil `s` gives nil. -/
abbrev slices.Compact.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {Et : go.GoType}
    [IntoValTyped (GF := GF) V Et] {S : go.GoType} [S ↓u go.SliceType Et]
    (s : GoSlice) (xs : List V) (eqv : V → V → Bool),
    {{ s ↦* xs ∗ slices.equalsAnswers (GF := GF) Et eqv xs }}
      (App (Val #(functions slices.Compact [S, Et])) (Val #s))
    {{ RET #(slice.mk s.ptr (W64 (slices.compactBy eqv xs).length) s.cap);
        s ↦* (slices.compactBy eqv xs ++
          List.replicate (xs.length - (slices.compactBy eqv xs).length) (zero_val V)) }}

end spec

end Perennial
