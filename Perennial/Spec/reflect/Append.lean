/-
`reflect.Append`'s spec.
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

/-- `Append(v, x...)` of a `Value` `v` of kind `Slice` (23), not read-only, of a slice type `S`
(underlying `[]E`), held indirectly in the variable `q` holding the slice `s` of elements `xs`
(addressable or not), and `Value`s `xvs` of `E` holding `ys` (`Value.holds`: direct or indirect,
addressable or not), not read-only, for an `E` that `Value.Set` has a spec for (not an interface;
`go.identByName` holds of it, or it is an unnamed slice type of such a type), and the new length not
overflowing: the `Value` (flag `Slice | flagIndir`, as `MakeSlice`'s) of a new variable holding a
slice of `xs ++ ys`. As with Go's `append`, `q` still holds `s`, but `s`'s elements and capacity are
given up: the new slice may be in place. -/
abbrev reflect.Append.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E uE : go.GoType}
    [S ↓u go.SliceType E] [E ↓u uE] [go.NotLayoutModelled S] [go.NotLayoutModelled E]
    [IntoValTyped (GF := GF) V E] (kE : Nat) (v : Value) (q : Loc) (dq : DFrac) (s : GoSlice)
    (xs : List V) (xsl : GoSlice) (dqx : DFrac) (xvs : List Value) (dqy : DFrac) (ys : List V),
  go.kindOf uE = some kE → go.isInterfaceType uE = false → go.isUntypedNil uE = false →
  (go.identByName E = true ∨ ∃ F, E = go.SliceType F ∧ go.identByName F = true) →
  v.typ_' = go.tok S → v.ptr' = interface.mkOk (go.PointerType S) #q →
  v.flag' &&& W64 31 = W64 23 → v.flag' &&& W64 96 = W64 0 →
  sint.Z s.len + sint.Z xsl.len < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ q ↦{dq} s ∗ s ↦* xs ∗
        ownSliceCap V s (DFrac.own 1) ∗ xsl ↦*{dqx} xvs ∗
        [∗list] x;y ∈ xvs;ys, x.holds E dqy y ∗ ⌜x.flag' &&& W64 96 = W64 0⌝ }}
      (App (App (Val (@! reflect.Append)) (Val #v)) (Val #xsl))
    {{ (q' : Loc) (s' : GoSlice),
        RET #(Value.mk (go.tok S) (interface.mkOk (go.PointerType S) #q') (W64 23 ||| W64 128));
        q ↦{dq} s ∗ q' ↦ s' ∗ s' ↦* (xs ++ ys) ∗ ownSliceCap V s' (DFrac.own 1) ∗ xsl ↦*{dqx} xvs ∗
        [∗list] x;y ∈ xvs;ys, x.holds E dqy y ∗ ⌜x.flag' &&& W64 96 = W64 0⌝ }}

end spec

end Perennial
