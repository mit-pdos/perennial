/- Specification of `math/big.Int.Binomial`. -/
module

public import Perennial.Proof.math.big.Binomial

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

/-- Compute the binomial coefficient using Pascal’s recurrence for its mathematical value. -/
abbrev math.big.Int.Binomial.spec : Prop :=
  ∀ (p : Loc) (z : _root_.Int) (n k : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p z }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Binomial")) (Val #n)) (Val #k))
    {{ RET #p; math.big.ownInt p (math.big.binomial (sint.Z n) (sint.Z k)) }}

end spec

end Perennial
