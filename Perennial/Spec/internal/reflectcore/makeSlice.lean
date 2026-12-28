/-
`internal.reflectcore.makeSlice`'s spec.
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

/-- `makeSlice[T](n, c)` for `0 ≤ n ≤ c`: `make([]T, n, c)`, in `any`, which is not the nil slice. -/
abbrev internal.reflectcore.makeSlice.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType}
    [IntoValTyped (GF := GF) V T] (n c : w64),
  0 ≤ sint.Z n → sint.Z n ≤ sint.Z c →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore }}
      (App (App (Val #(functions makeSlice [T])) (Val #n)) (Val #c))
    {{ (sl : GoSlice), RET #(interface.mkOk (go.SliceType T) #sl);
        sl ↦* (List.replicate (sint.nat n) (zero_val V)) ∗
        ownSliceCapZero V sl (DFrac.own 1) ∗ ⌜sl.cap = c ∧ sl ≠ slice.nil⌝ }}

end spec

end Perennial
