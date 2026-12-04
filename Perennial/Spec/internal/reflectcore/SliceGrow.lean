/-
`internal.reflectcore.SliceGrow`'s spec.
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

/-- `SliceGrow(t, p, n)` of a token (or any `any(p')`) of `*T`, `p : *[]T` holding `s`, `0 ≤ n`
and `cap(s) < len(s)+n` (no overflow): `*p = slices.Grow(s, n)` (`sliceGrow[T]`), its capacity
zero past `cap(s)`. -/
abbrev internal.reflectcore.SliceGrow.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T] (v : val) (q : Loc) (s : GoSlice) (xs : List V) (n : w64),
  0 ≤ sint.Z n → sint.Z s.cap < sint.Z s.len + sint.Z n →
  sint.Z s.len + sint.Z n < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ q ↦ s ∗ s ↦* xs ∗
        ownSliceCap V s (DFrac.own 1) }}
      (App (App (App (Val (@! SliceGrow)) (Val #(interface.mkOk (go.PointerType T) v)))
        (Val #(interface.mkOk (go.PointerType (go.SliceType T)) #q))) (Val #n))
    {{ (s' : GoSlice), RET #(); q ↦ s' ∗ s' ↦* xs ∗ ownSliceCapZeroFrom V s' s.cap (DFrac.own 1) ∗
        ⌜s'.len = s.len ∧ sint.Z s.len + sint.Z n ≤ sint.Z s'.cap⌝ }}

end spec

end Perennial
