/- Specification of math/big.Float.Float64. -/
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

/-- Round and pack a nonzero integer held in a finite Float. -/
abbrev math.big.Float.Float64.spec : Prop :=
  ∀ (p : Loc) (a : math.big.Float) (ws : List w64), natNormalized ws → 0 < ws.length →
    64*ws.length < 2^32 → a.form' = W8 1 → 53 < a.prec'.toNat →
    0 < a.exp'.toNat → a.exp'.toNat < 2^31 →
    let y := packedFloat (roundingBits ws) a.exp'.toNat a.neg'
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ p ↦ a ∗ a.mant' ↦* ws }}
      (App (Val (p @!! go.GoType.PointerType math.big.Float.ty @!! go!"Float64")) (Val #()))
    {{ RET (PairV #y.1 #y.2); p ↦ a ∗ a.mant' ↦* ws }}

end spec

end Perennial
