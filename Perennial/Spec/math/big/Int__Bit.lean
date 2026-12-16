/-
`math/big.(*Int).Bit`'s spec.
-/
module

public import Perennial.Proof.math.big.Bit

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

/-- Read any nonnegative bit index with infinite sign extension. -/
abbrev math.big.Int.Bit.fracSpec (dq : DFrac) : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (i : w64), 0 ≤ sint.Z i →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p x dq }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Bit")) (Val #i))
    {{ RET #(W64 (math.big.bitAt x i.toNat)); math.big.ownInt p x dq }}

abbrev math.big.Int.Bit.spec : Prop :=
  math.big.Int.Bit.fracSpec (GF := GF) (hG := hG) (.own 1)

end spec

end Perennial
