/-
`math/big.(*Int).FillBytes`'s spec.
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

/-- Fill b with the zero-padded big-endian absolute value. The value must fit in b. -/
abbrev math.big.Int.FillBytes.fracSpec (dq : DFrac) : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (b : GoSlice) (bs : List w8),
    (x.natAbs : _root_.Int) < 256 ^ bs.length →
    {{ math.big.ownInt (GF := GF) p x dq ∗ b ↦* bs }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"FillBytes")) (Val #b))
    {{ RET #b; ∃ vs : List w8, math.big.ownInt p x dq ∗ b ↦* vs ∗
        ⌜vs.length = bs.length ∧ math.big.byteValue vs = x.natAbs⌝ }}

abbrev math.big.Int.FillBytes.spec : Prop :=
  math.big.Int.FillBytes.fracSpec (GF := GF) (hG := hG) (.own 1)

end spec

end Perennial
