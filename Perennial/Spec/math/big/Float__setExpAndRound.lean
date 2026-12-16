/- Specification of math/big.Float.setExpAndRound. -/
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

/-- Set an in-range integer exponent and retain the exact mantissa. -/
abbrev math.big.Float.setExpAndRound.spec : Prop :=
  ∀ (z : Loc) (x : Nat) (a : math.big.Float) (ws : List w64) (n : w64),
    IntegerMantissa x ws → a.mode' = W8 0 → a.prec'.toNat = Nat.max (x.log2+1) 64 →
    n.toNat = x.log2+1 → n.toNat < 2^31 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦ a ∗ a.mant' ↦* ws }}
      (App (App (Val (z @!! go.GoType.PointerType math.big.Float.ty @!! go!"setExpAndRound"))
        (Val #n)) (Val #(W64 0)))
    {{ RET #(); z ↦ { a with form' := W8 1, exp' := W32 n.toNat, acc' := W8 0 } ∗ a.mant' ↦* ws }}

end spec

end Perennial
