/-
`reflect.Value.Set`'s spec.
-/
module

public import Perennial.Proof.reflect.Holds

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- `v.Set(x)` of the addressable `Value` of the variable `l : *T` (`Elem()` of a `reflPtr`,
`reflElem`), for a non-interface `T` (of a kind) that `go.identByName` holds of (a defined type
without type arguments, or a pointer to one) or an unnamed slice type `[]E` of such an `E` (as
`[]*Member`, where equal tokens are Go's type identity too), and `x` the `Value` of a value `y : V`
of `T`, direct, or
indirect in a variable it owns a fraction `dq` of, addressable or not (`Value.holds`; what
`ValueOf`, `Zero`, `MakeSlice`, `Elem()` and `Index` return), and not read-only: `*l = y`, and `x`
still holds `y`. (The model's other cases,
assignment to an interface variable and between types with identical underlying types, have no
spec yet.) -/
abbrev reflect.Value.Set.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T uT : go.GoType} [T ↓u uT]
    [go.NotLayoutModelled T] [IntoValTyped (GF := GF) V T] (kT : Nat) (l : Loc) (w y : V)
    (xv : Value) (dq : DFrac),
  go.kindOf uT = some kT → go.isInterfaceType uT = false → go.isUntypedNil uT = false →
  (go.identByName T = true ∨ ∃ E, T = go.SliceType E ∧ go.identByName E = true) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ l ↦ w ∗
        xv.holds T dq y ∗ ⌜xv.flag' &&& W64 96 = W64 0⌝ }}
      (App (Val ((Value.mk (go.tok T) (interface.mkOk (go.PointerType T) #l)
        (W64 kT ||| W64 128 ||| W64 256)) @!! Value.ty @!! go!"Set")) (Val #xv))
    {{ RET #(); l ↦ y ∗ xv.holds T dq y }}

end spec

end Perennial
