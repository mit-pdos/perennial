/-
`reflect.Copy`'s spec.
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

/-- `Copy(dst, src)` of two `Value`s of kind `Slice` (23) of one slice type `S` (underlying
`[]E`, `E` not an interface), each held indirectly in a variable with flag `Slice | flagIndir`
(`qd` holding `sd`, `qs` holding `ss`, as `MakeSlice` and an indirect `ValueOf` return them), with disjoint
elements (`sd ↦* xd`, `ss ↦*{dq} xs`; k8s's `growSlice` copies into a fresh `MakeSlice`): the
first `n = min(len(xd), len(xs))` elements of `xs` are stored into `sd`, and `n` is returned. -/
abbrev reflect.Copy.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {S E uE : go.GoType}
    [S ↓u go.SliceType E] [E ↓u uE] [go.NotLayoutModelled S] [go.NotLayoutModelled E]
    [IntoValTyped (GF := GF) V E] (qd qs : Loc) (dqd dqs dq : DFrac)
    (sd ss : GoSlice) (xd xs : List V),
  go.isInterfaceType uE = false → go.isUntypedNil uE = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ qd ↦{dqd} sd ∗ qs ↦{dqs} ss ∗
        sd ↦* xd ∗ ss ↦*{dq} xs }}
      (App (App (Val (@! reflect.Copy))
        (Val #(Value.mk (go.tok S) (interface.mkOk (go.PointerType S) #qd) (W64 23 ||| W64 128))))
        (Val #(Value.mk (go.tok S) (interface.mkOk (go.PointerType S) #qs) (W64 23 ||| W64 128))))
    {{ RET #(W64 (min xd.length xs.length)); qd ↦{dqd} sd ∗ qs ↦{dqs} ss ∗
        sd ↦* (xs.take (min xd.length xs.length) ++ xd.drop (min xd.length xs.length)) ∗
        ss ↦*{dq} xs }}

end spec

end Perennial
