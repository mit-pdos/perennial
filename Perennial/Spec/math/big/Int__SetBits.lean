/-
`math/big.Int.SetBits`'s spec.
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

/-- The receiver takes ownership of the input array. Its magnitude is the
normalized prefix of that array, including when the input has high zero words. -/
abbrev math.big.Int.SetBits.spec : Prop :=
  ∀ (p : Loc) (z : _root_.Int) (s : GoSlice) (ws : List w64),
    {{ math.big.ownInt (GF := GF) p z ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"SetBits")) (Val #s))
    {{ RET #p; ∃ (a : Int') (vs : List w64),
        p ↦ a ∗ a.abs' ↦* vs ∗ ownSliceCap w64 a.abs' (DFrac.own 1) ∗
        ⌜a.neg' = false ∧ a.abs' = slice.slice s w64 (W64 0) a.abs'.len ∧
          vs = ws.take vs.length ∧ natNormalized vs ∧ natValue vs = natValue ws⌝ }}

end spec

end Perennial
