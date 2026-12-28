/-
`reflect.MakeSlice`'s spec.
-/
module

public import Perennial.Proof.reflect.Base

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

/-- `MakeSlice(typ, n, c)` for the `Type` of a slice type `S` (underlying `[]E`;
`rtype.mk (go.tok S)` in the interface `Type`) and `0 ≤ n ≤ c` (the model's panics on a
non-slice type, a negative length or capacity and `len > cap` excluded): the indirect `Value`
of kind `Slice` (23) with flag `Slice | flagIndir` (not addressable) holding `any(q)` for a new
variable `q : *S` holding `S(make([]E, n, c))`, which is not the nil slice. -/
abbrev reflect.MakeSlice.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E : go.GoType}
    [S ↓u go.SliceType E] [go.NotLayoutModelled S] [IntoValTyped (GF := GF) V E] (n c : w64),
  0 ≤ sint.Z n → sint.Z n ≤ sint.Z c →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (App (Val (@! MakeSlice)) (Val #(interface.mkOk rtype.ty #(rtype.mk (go.tok S)))))
        (Val #n)) (Val #c))
    {{ (q : Loc) (sl : GoSlice), RET #(Value.mk (go.tok S) (interface.mkOk (go.PointerType S) #q)
        (W64 23 ||| W64 128)); q ↦ sl ∗ sl ↦* (List.replicate (sint.nat n) (zero_val V)) ∗
        ownSliceCapZero V sl (DFrac.own 1) ∗ ⌜sl.cap = c ∧ sl ≠ slice.nil⌝ }}

end spec

end Perennial
