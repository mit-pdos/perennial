/-
`math/big.(*Int).Bits`'s spec.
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

/-- `(*Int).Bits` returns the shared, normalized little-endian magnitude. -/
abbrev math.big.Int.Bits.spec : Prop :=
  ∀ (p : Loc) (z : _root_.Int),
    {{ math.big.ownInt (GF := GF) p z }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Bits")) (Val #()))
    {{ (s : GoSlice), RET #s; ∃ (x : Int') (ws : List w64),
      p ↦ x ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ ⌜s = x.abs' ∧ (z = if x.neg' then -natValue ws else natValue ws) ∧
        natNormalized ws ∧ (ws = [] → x.neg' = false)⌝ }}

end spec

end Perennial
