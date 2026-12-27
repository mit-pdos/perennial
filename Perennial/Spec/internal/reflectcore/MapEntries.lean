/-
`internal.reflectcore.MapEntries`'s spec.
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

/-- `MapEntries(k, e, m)` of tokens (or any pointer-anys) of `*Kt` and `*Vt` and `m : map[Kt]Vt`
(possibly nil), with the entries `E`: pointers, in `any`, to new variables holding the keys and the
elements, entry by entry, each entry of `E` once, in some order (`mapEntries[Kt, Vt]`). The map is
only read. -/
abbrev internal.reflectcore.MapEntries.spec : Prop :=
  ∀ {K V : Type} [ZeroVal K] [DecidableEq K] [MapKeys K] [ZeroVal V] [go.IntoValInj K]
    [TypedPointsto (GF := GF) K] [TypedPointsto (GF := GF) V] (Kt Vt : go.GoType)
    [IntoValTyped (GF := GF) K Kt] [IntoValTyped (GF := GF) V Vt] (vk ve : val) (m : Loc)
    (dq : DFrac) (E : GMap K V),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.reflectcore ∗ reflect.ownMapOrNil m dq E }}
      (App (App (App (Val (@! MapEntries)) (Val #(interface.mkOk (go.PointerType Kt) vk)))
        (Val #(interface.mkOk (go.PointerType Vt) ve)))
        (Val #(interface.mkOk (go.MapType Kt Vt) #m)))
    {{ (ks vs : GoSlice) (es : List (reflect.MapEntry K V Loc)), RET (PairV #ks #vs);
        reflect.ownMapOrNil m dq E ∗ ⌜reflect.isEntries es E⌝ ∗
        ks ↦* es.map (fun e => interface.mkOk (go.PointerType Kt) #e.keyH) ∗
        vs ↦* es.map (fun e => interface.mkOk (go.PointerType Vt) #e.elemH) ∗
        [∗list] e ∈ es, e.keyH ↦ e.key ∗ e.elemH ↦ e.elem }}

end spec

end Perennial
