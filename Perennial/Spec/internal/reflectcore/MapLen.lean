/-
`internal.reflectcore.MapLen`'s spec.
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

/-- `MapLen(k, e, m)` of tokens (or any pointer-anys) of `*Kt` and `*Vt` and `m : map[Kt]Vt`:
`len(m)` (`mapLen[Kt, Vt]`). -/
abbrev internal.reflectcore.MapLen.spec : Prop :=
  ∀ {K V : Type} [ZeroVal K] [DecidableEq K] [MapKeys K] [ZeroVal V] [go.IntoValInj K]
    (Kt Vt : go.GoType) (vk ve : val) (m : Loc) (dq : DFrac) (E : GMap K V),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ reflect.ownMapOrNil m dq E }}
      (App (App (App (Val (@! MapLen)) (Val #(interface.mkOk (go.PointerType Kt) vk)))
        (Val #(interface.mkOk (go.PointerType Vt) ve)))
        (Val #(interface.mkOk (go.MapType Kt Vt) #m)))
    {{ RET #(W64 (GMap.size E)); reflect.ownMapOrNil m dq E ∗ ⌜GMap.size E < 2 ^ 63⌝ }}

end spec

end Perennial
