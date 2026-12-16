/- Specification of math/big.Float.round. -/
module

public import Perennial.Proof.math.big.Binary64

@[expose] public section

noncomputable section

namespace Perennial.math.big

open math.big
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- Rounding to a precision that can hold every bit of the integer. -/
abbrev exactRound : Prop :=
  ∀ (z : Loc) (x : Nat) (a : Float) (ws : List w64),
    IntegerMantissa x ws → a.form' = W8 1 → a.mode' = W8 0 →
    a.prec'.toNat = Nat.max (x.log2+1) 64 → 64*ws.length < 2^32 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦ a ∗ a.mant' ↦* ws }}
      (App (Val (z @!! go.GoType.PointerType Float.ty @!! go!"round")) (Val #(W64 0)))
    {{ RET #(); z ↦ { a with acc' := W8 0 } ∗ a.mant' ↦* ws }}

abbrev roundSignificand : Prop :=
  ∀ (z : Loc) (a : Float) (ws : List w64),
    natNormalized ws → 0 < ws.length → 64*ws.length < 2^32 →
    a.form' = W8 1 → a.mode' = W8 0 → a.prec' = W32 53 → a.exp'.toNat < 2^31 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦ a ∗ a.mant' ↦* ws ∗
        ownSliceCap w64 a.mant' (DFrac.own 1) }}
      (App (Val (z @!! go.GoType.PointerType Float.ty @!! go!"round")) (Val #(W64 0)))
    {{ RET #(); roundedFloat z (roundingBits ws) a.exp' a.neg' }}

end spec

end Perennial.math.big

namespace Perennial

open math.big
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- The two precisions needed to convert an integer, exact and 53 bits. -/
abbrev math.big.Float.round.spec : Prop :=
  exactRound (GF := GF) (hG := hG) ∧ roundSignificand (GF := GF) (hG := hG)

end spec

end Perennial
