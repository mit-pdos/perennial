/-
`reflect.Value.assignTo`'s spec.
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

/-- `x.assignTo(context, dst, target)` of a `Value` `x` of a type `T` that `go.identByName`
holds of (a defined type without type arguments, or a pointer to one), or of an unnamed slice
type `[]E` of such an `E` (`[]*Member`), direct or indirect, addressable or not, not
read-only or a method value, to `dst` the token of `T` itself: a `Value` of `T` holding `x`'s
pointer, with `x`'s `flagIndir`. (The model's other cases have no spec yet.) -/
abbrev reflect.Value.assignTo.spec : Prop :=
  ∀ {T uT : go.GoType} [T ↓u uT] [go.NotLayoutModelled T] (kT : Nat) (xv : Value) (ctx : GoString)
    (target : GoInterface),
  go.kindOf uT = some kT →
  (go.identByName T = true ∨ ∃ E, T = go.SliceType E ∧ go.identByName E = true) →
  xv.typ_' = go.tok T →
  xv.flag' &&& W64 512 = W64 0 → xv.flag' &&& W64 96 = W64 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (App (Val (xv @!! Value.ty @!! go!"assignTo")) (Val #ctx)) (Val #(go.tok T)))
        (Val #target))
    {{ (fl : w64), RET #(Value.mk (go.tok T) xv.ptr' fl); ⌜fl &&& W64 128 = xv.flag' &&& W64 128⌝ }}

end spec

end Perennial
