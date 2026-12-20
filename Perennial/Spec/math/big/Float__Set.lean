/- Specification of math/big.Float.Set. -/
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

/-- Copy a finite high-precision value to a fresh binary64 precision target. -/
abbrev math.big.Float.Set.spec : Prop :=
  ∀ (z p : Loc) (a : math.big.Float) (ws : List w64), natNormalized ws → 0 < ws.length →
    64*ws.length < 2^32 → a.form' = W8 1 → 53 < a.prec'.toNat → a.exp'.toNat < 2^31 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦ binary64Target ∗ p ↦ a ∗ a.mant' ↦* ws }}
      (App (Val (z @!! go.GoType.PointerType math.big.Float.ty @!! go!"Set")) (Val #p))
    {{ RET #z; roundedFloat z (roundingBits ws) a.exp' a.neg' ∗ p ↦ a ∗ a.mant' ↦* ws }}

end spec

end Perennial
