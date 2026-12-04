/-
`internal.reflectcore.sliceLen`'s spec.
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

/-- `sliceLen[T](p)` for `p : *[]T`: `len(*p)`. -/
abbrev internal.reflectcore.sliceLen.spec : Prop :=
  ∀ (T : go.GoType) (q : Loc) (dq : DFrac) (s : GoSlice),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ q ↦{dq} s }}
      (App (Val #(functions sliceLen [T]))
        (Val #(interface.mkOk (go.PointerType (go.SliceType T)) #q)))
    {{ RET #s.len; q ↦{dq} s }}

end spec

end Perennial
