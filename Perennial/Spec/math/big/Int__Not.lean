/-
`math/big.(*Int).Not`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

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

/-- Set p to the infinite two's-complement complement of x and return p. -/
abbrev math.big.Int.Not.spec : Prop :=
  ∀ (p q : Loc) (z x : _root_.Int),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt q x ∗
        (if p = q then iprop(True) else math.big.ownInt p z) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Not")) (Val #q))
    {{ RET #p; math.big.ownInt p (-x - 1) ∗
        (if p = q then iprop(True) else math.big.ownInt q x) }}

end spec

end Perennial
