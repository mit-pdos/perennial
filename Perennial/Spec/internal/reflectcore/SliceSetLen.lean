/-
`internal.reflectcore.SliceSetLen`'s spec.
-/
module

public import Perennial.Proof.internal.reflectcore.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

/-- `SliceSetLen(t, p, n)` of a token (or any `any(p')`) of `*T`, `p : *[]T` and
`0 ≤ n ≤ cap(*p)`: `*p = (*p)[:n]` (`sliceSetLen[T]`). -/
abbrev internal.reflectcore.SliceSetLen.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T] (v : val) (q : Loc) (s : GoSlice) (n : w64),
  0 ≤ sint.Z n → sint.Z n ≤ sint.Z s.cap →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ q ↦ s }}
      (App (App (App (Val (@! SliceSetLen)) (Val #(interface.mkOk (go.PointerType T) v)))
        (Val #(interface.mkOk (go.PointerType (go.SliceType T)) #q))) (Val #n))
    {{ RET #(); q ↦ slice.slice s V (W64 0) n }}

end spec

end Perennial
