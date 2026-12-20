/-
`math/big.(*Int).Bytes`'s spec.
-/
module

public import Perennial.Proof.math.big.Bytes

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

/-- Return the shortest unsigned big-endian encoding of the absolute value. Zero gives an empty slice. -/
abbrev math.big.Int.Bytes.fracSpec (dq : DFrac) : Prop :=
  ∀ (p : Loc) (x : _root_.Int),
    {{ math.big.ownInt (GF := GF) p x dq }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Bytes")) (Val #()))
    {{ (b : GoSlice), RET #b; ∃ bs : List w8, math.big.ownInt p x dq ∗
        b ↦* bs ∗ ownSliceCap w8 b (DFrac.own 1) ∗
        ⌜math.big.byteValue bs = x.natAbs ∧ bs.head? ≠ some (W8 0)⌝ }}

abbrev math.big.Int.Bytes.spec : Prop :=
  math.big.Int.Bytes.fracSpec (GF := GF) (hG := hG) (.own 1)

end spec

end Perennial
