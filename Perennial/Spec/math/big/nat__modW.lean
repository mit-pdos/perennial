/-
`math/big.nat.modW`'s spec.
-/
module

public import Perennial.Proof.math.big.Operand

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

/-- Compute a word remainder without modifying the dividend. -/
abbrev math.big.nat.modW.spec : Prop :=
  ∀ (x : GoSlice) (xs : List w64) (dq : DFrac) (y : w64), 0 < uint.Z y →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ x ↦*{dq} xs }}
      (App (Val (x @!! nat.ty @!! go!"modW")) (Val #y))
    {{ (r : w64), RET #r; x ↦*{dq} xs ∗ ⌜uint.Z r = natValue xs % uint.Z y⌝ }}

end spec

end Perennial
