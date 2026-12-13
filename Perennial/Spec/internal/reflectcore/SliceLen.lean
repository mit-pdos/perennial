/-
`internal.reflectcore.SliceLen`'s spec.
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

/-- `SliceLen(t, p)` of a token (or any `any(p')`) of `*T` and `p : *[]T`: `len(*p)`
(`sliceLen[T]`). -/
abbrev internal.reflectcore.SliceLen.spec : Prop :=
  ∀ (T : go.GoType) (v : val) (q : Loc) (dq : DFrac) (s : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ q ↦{dq} s }}
      (App (App (Val (@! SliceLen)) (Val #(interface.mkOk (go.PointerType T) v)))
        (Val #(interface.mkOk (go.PointerType (go.SliceType T)) #q)))
    {{ RET #s.len; q ↦{dq} s }}

end spec

end Perennial
