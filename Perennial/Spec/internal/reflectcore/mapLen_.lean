/-
`internal.reflectcore.mapLen`'s spec.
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

/-- `mapLen[Kt, Vt](m)` for `m : map[Kt]Vt` in `any`: `len(m)`, the number of entries (0 for a nil
map), below `2^63`. -/
abbrev internal.reflectcore.mapLen.spec : Prop :=
  ∀ {K V : Type} [ZeroVal K] [DecidableEq K] [MapKeys K] [ZeroVal V] [go.IntoValInj K]
    (Kt Vt : go.GoType) (m : Loc) (dq : DFrac) (E : GMap K V),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ reflect.ownMapOrNil m dq E }}
      (App (Val #(functions mapLen [Kt, Vt])) (Val #(interface.mkOk (go.MapType Kt Vt) #m)))
    {{ RET #(W64 (GMap.size E)); reflect.ownMapOrNil m dq E ∗ ⌜GMap.size E < 2 ^ 63⌝ }}

end spec

end Perennial
