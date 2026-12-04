/-
`internal.reflectcore.SliceCap`'s spec.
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

/-- `SliceCap(t, p)` of a token (or any `any(p')`) of `*T` and `p : *[]T`: `cap(*p)`
(`sliceCap[T]`). -/
abbrev internal.reflectcore.SliceCap.spec : Prop :=
  ∀ (T : go.GoType) (v : val) (q : Loc) (dq : DFrac) (s : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ q ↦{dq} s }}
      (App (App (Val (@! SliceCap)) (Val #(interface.mkOk (go.PointerType T) v)))
        (Val #(interface.mkOk (go.PointerType (go.SliceType T)) #q)))
    {{ RET #s.cap; q ↦{dq} s }}

end spec

end Perennial
