/-
`reflect.copyVal`'s spec.
-/
module

public import Perennial.Proof.reflect.Holds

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

/-- `copyVal(t, fl, p)` of the token of a type `T` of kind `k`, a flag `fl` of `k` and a read-only
bit `ro`, and `any(p)` for a variable `p` holding `x`, which it takes: a `Value` holding `x`, with
the flag `fl`, and `flagIndir` if it holds `x` in a variable. -/
abbrev reflect.copyVal.spec : Prop :=
  ∀ {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] {T : go.GoType} [go.NotLayoutModelled T]
    [IntoValTyped (GF := GF) V T] (k n : Nat) (d : Bool) (ro : w64) (p : Loc) (x : V),
  go.kindOf (_root_.Perennial.underlying T) = some k → reflect.directIfaceN n T = some d →
  (ro = W64 0 ∨ ro = W64 32) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect ∗ p ↦ x }}
      (App (App (App (Val (@! copyVal)) (Val #(go.tok T))) (Val #(ro ||| W64 k)))
        (Val #(interface.mkOk (go.PointerType T) #p)))
    {{ (v : Value), RET #v; v.holds T (DFrac.own 1) x ∗ ⌜v.flag' &&& W64 352 = ro⌝ }}

end spec

end Perennial
