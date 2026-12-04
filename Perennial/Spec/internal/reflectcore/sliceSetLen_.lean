/-
`internal.reflectcore.sliceSetLen`'s spec.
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

/-- `sliceSetLen[T](p, n)` for `p : *[]T` and `0 ≤ n ≤ cap(*p)`: `*p = (*p)[:n]`. -/
abbrev internal.reflectcore.sliceSetLen.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T] (q : Loc) (s : GoSlice) (n : w64),
  0 ≤ sint.Z n → sint.Z n ≤ sint.Z s.cap →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ q ↦ s }}
      (App (App (Val #(functions sliceSetLen [T]))
        (Val #(interface.mkOk (go.PointerType (go.SliceType T)) #q))) (Val #n))
    {{ RET #(); q ↦ slice.slice s V (W64 0) n }}

end spec

end Perennial
