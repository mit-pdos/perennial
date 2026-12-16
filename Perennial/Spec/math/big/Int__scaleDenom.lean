/- Specification of `math/big.Int.scaleDenom`. -/
module

public import Perennial.Proof.math.big.ProductInputs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- An empty denominator represents one. Otherwise multiply by its unsigned value. -/
abbrev math.big.Int.scaleDenom.spec : Prop :=
  ∀ (stk : Loc) (n : w64) (p q : Loc) (z x : _root_.Int) (f : GoSlice) (fs : List w64) (dq : DFrac),
    math.big.natNormalized fs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.optionalStack stk n ∗
        math.big.ownInt q x ∗ (if p = q then iprop(True) else math.big.ownInt p z) ∗
        f ↦*{dq} fs ∗ ownSliceCap w64 f dq }}
      (App (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"scaleDenom"))
        (Val #stk)) (Val #q)) (Val #f))
    {{ RET #(); math.big.optionalStack stk n ∗ math.big.ownInt p (if fs = [] then x else x * math.big.natValue fs) ∗
        (if p = q then iprop(True) else math.big.ownInt q x) ∗ f ↦*{dq} fs ∗ ownSliceCap w64 f dq }}

end spec

end Perennial
