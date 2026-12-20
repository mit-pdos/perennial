/-
`math/big.nat.bitLen`'s spec.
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

/-- Exact bit length of a normalized magnitude. -/
abbrev math.big.nat.bitLen.spec : Prop :=
  ∀ (s : GoSlice) (ws : List w64) (dq : DFrac), natNormalized ws →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ s ↦*{dq} ws }}
      (App (Val (s @!! nat.ty @!! go!"bitLen")) (Val #()))
    {{ (r : w64), RET #r; s ↦*{dq} ws ∗
        ⌜sint.Z r = if natValue ws = 0 then 0 else
          ((natValue ws).toNat.log2 : _root_.Int) + 1⌝ }}

end spec

end Perennial
