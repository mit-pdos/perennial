/-
`math/big.basicMul`'s spec.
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

/-- Schoolbook multiplication into a separate full-width result buffer. -/
abbrev math.big.basicMul.spec : Prop :=
  ∀ (z x y : GoSlice) (zs xs ys : List w64) (dx dy : DFrac),
    sint.Z z.len = sint.Z x.len + sint.Z y.len → 0 < xs.length →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (App (Val (@! basicMul)) (Val #z)) (Val #x)) (Val #y))
    {{ RET #(); ∃ rs : List w64, z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
        ⌜natValue rs = natValue xs * natValue ys⌝ }}

end spec

end Perennial
