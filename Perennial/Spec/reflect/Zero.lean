/-
`reflect.Zero`'s spec.
-/
module

public import Perennial.Proof.reflect.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

/-- `Zero(typ)` for the `Type` of `T` (`rtype.mk (go.tok T)` in the interface `Type`), of kind
`k`, whose `directIfaceN` is defined (`directIfaceN_of_kind`), as `ValueOf` of the zero `T`:
* for a type an interface stores indirectly (`directIfaceN n T = some false`), the indirect
  `Value` holding `any(q)` for a new variable `q` holding the zero `T`, with flag
  `k | flagIndir` (not addressable);
* for another (`Chan`, `Func`, `Map`, `Pointer`, `UnsafePointer`, ...), the direct `Value`
  holding the zero `T`, with flag `k`. -/
abbrev reflect.Zero.spec : Prop :=
  (∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [go.NotLayoutModelled T] [IntoValTyped (GF := GF) V T] (k n : Nat),
  go.kindOf u = some k → reflect.directIfaceN n T = some false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! Zero)) (Val #(interface.mkOk rtype.ty #(rtype.mk (go.tok T)))))
    {{ (q : Loc), RET #(Value.mk (go.tok T) (interface.mkOk (go.PointerType T) #q)
        (W64 k ||| W64 128)); q ↦ zero_val V }}) ∧
  (∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T u : go.GoType} [T ↓u u]
    [go.NotLayoutModelled T] [IntoValTyped (GF := GF) V T] (k n : Nat),
  go.kindOf u = some k → reflect.directIfaceN n T = some true →
  go.isInterfaceType u = false → go.isUntypedNil u = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (Val (@! Zero)) (Val #(interface.mkOk rtype.ty #(rtype.mk (go.tok T)))))
    {{ RET #(Value.mk (go.tok T) (interface.mkOk T #(zero_val V)) (W64 k)); True }})

end spec

end Perennial
