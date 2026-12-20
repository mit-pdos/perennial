/-
`math/big.(*Int).Lsh`'s spec.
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

/-- Left shift by an unsigned bit count. -/
abbrev math.big.Int.Lsh.spec : Prop :=
  ∀ (p q : Loc) (z x : _root_.Int) (u : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt q x ∗
        (if p = q then iprop(True) else math.big.ownInt p z) }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Lsh")) (Val #q)) (Val #u))
    {{ RET #p; math.big.ownInt p (x <<< u.toNat) ∗
        (if p = q then iprop(True) else math.big.ownInt q x) }}

end spec

end Perennial
