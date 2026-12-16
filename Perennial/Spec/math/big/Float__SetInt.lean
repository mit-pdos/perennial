/- Specification of math/big.Float.SetInt. -/
module

public import Perennial.Proof.math.big.Binary64

@[expose] public section

noncomputable section

namespace Perennial

open math.big
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Convert a nonzero integer exactly into a fresh temporary Float. -/
abbrev math.big.Float.SetInt.spec : Prop :=
  ∀ (z p : Loc) (x : Int), x ≠ 0 → x.natAbs.log2+1 < 2^31 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦ (Perennial.zero_val math.big.Float) ∗ ownInt p x }}
      (App (Val (z @!! go.GoType.PointerType math.big.Float.ty @!! go!"SetInt")) (Val #p))
    {{ RET #z; exactFloat z x ∗ ownInt p x }}

end spec

end Perennial
