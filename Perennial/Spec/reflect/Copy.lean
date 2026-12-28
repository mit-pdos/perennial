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

/-- `Copy(dst, src)` of two `Value`s of kind `Slice` (23), not read-only, of slice types `Sd` and
`Ss` with the same element type (underlying `[]E`, `E` not an interface), each held indirectly in a
variable (`qd` holding `sd`, `qs` holding `ss`), addressable or not (as `Elem()` and `Index`, or
`MakeSlice` and an indirect `ValueOf`, return them), with disjoint elements (`sd ↦* xd`,
`ss ↦*{dq} xs`): the first `n = min(len(xd), len(xs))` elements of `xs` are stored into `sd`, and
`n` is returned. (Overlapping slices, and elements of an interface type, have no spec yet.) -/
abbrev reflect.Copy.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {Sd Ss E uE : go.GoType}
    [Sd ↓u go.SliceType E] [Ss ↓u go.SliceType E] [E ↓u uE] [go.NotLayoutModelled Sd]
    [go.NotLayoutModelled Ss] [go.NotLayoutModelled E]
    [IntoValTyped (GF := GF) V E] (vd vs : Value) (qd qs : Loc) (dqd dqs dq : DFrac)
    (sd ss : GoSlice) (xd xs : List V),
  vd.typ_' = go.tok Sd → vd.ptr' = interface.mkOk (go.PointerType Sd) #qd →
  vd.flag' &&& W64 31 = W64 23 → vd.flag' &&& W64 96 = W64 0 →
  vs.typ_' = go.tok Ss → vs.ptr' = interface.mkOk (go.PointerType Ss) #qs →
  vs.flag' &&& W64 31 = W64 23 → vs.flag' &&& W64 96 = W64 0 →
  go.isInterfaceType uE = false → go.isUntypedNil uE = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ qd ↦{dqd} sd ∗ qs ↦{dqs} ss ∗
        sd ↦* xd ∗ ss ↦*{dq} xs }}
      (App (App (Val (@! reflect.Copy)) (Val #vd)) (Val #vs))
    {{ RET #(W64 (min xd.length xs.length)); qd ↦{dqd} sd ∗ qs ↦{dqs} ss ∗
        sd ↦* (xs.take (min xd.length xs.length) ++ xd.drop (min xd.length xs.length)) ∗
        ss ↦*{dq} xs }}

end spec

end Perennial
