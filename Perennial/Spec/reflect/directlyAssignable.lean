/-
`reflect.directlyAssignable`'s spec.
-/
module

public import Perennial.Proof.reflect.Base
public import Perennial.Proof.internal.reflectlite.Base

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

/-- `directlyAssignable(T, V)` of the tokens of two types, where the model decides it:
* the same type `T`, which `go.identByName` holds of, or an unnamed slice type `[]E` of such an `E`: `true`;
* different types, both defined, of different kinds, or of different underlying types of a kind other than channel,
  function, interface and struct: `false`.

(The model's other cases have no spec yet.) -/
abbrev reflect.directlyAssignable.spec : Prop :=
  (∀ (T : go.GoType),
  (go.identByName T = true ∨ ∃ E, T = go.SliceType E ∧ go.identByName E = true) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (Val (@! directlyAssignable)) (Val #(go.tok T))) (Val #(go.tok T)))
    {{ RET #true; True }}) ∧
  (∀ {T V uT uV : go.GoType} [T ↓u uT] [V ↓u uV] [go.NotLayoutModelled T] [go.NotLayoutModelled V]
    (kT kV : Nat),
  go.kindOf uT = some kT → go.kindOf uV = some kV → T ≠ V →
  ((internal.reflectlite.isDefinedT T && internal.reflectlite.isDefinedT V) = true ∨
    kT ≠ kV ∨ (uT ≠ uV ∧ kT ≠ 18 ∧ kT ≠ 19 ∧ kT ≠ 20 ∧ kT ≠ 25)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.reflect }}
      (App (App (Val (@! directlyAssignable)) (Val #(go.tok T))) (Val #(go.tok V)))
    {{ RET #false; True }})

end spec

end Perennial
