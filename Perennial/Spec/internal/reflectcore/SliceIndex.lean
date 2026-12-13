/-
`internal.reflectcore.SliceIndex`'s spec.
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

/-- `SliceIndex(t, p, i)` of a token (or any `any(p')`) of `*T`, `p : *[]T` and `i` in range:
`&(*p)[i]`, in `any` (`sliceIndex[T]`). -/
abbrev internal.reflectcore.SliceIndex.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T] (v : val) (q : Loc) (dq : DFrac) (s : GoSlice) (i : w64),
  0 ≤ sint.Z i → sint.Z i < sint.Z s.len →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ q ↦{dq} s }}
      (App (App (App (Val (@! SliceIndex)) (Val #(interface.mkOk (go.PointerType T) v)))
        (Val #(interface.mkOk (go.PointerType (go.SliceType T)) #q))) (Val #i))
    {{ RET #(interface.mkOk (go.PointerType T) #(sliceIndexRef V (sint.Z i) s)); q ↦{dq} s }}

end spec

end Perennial
