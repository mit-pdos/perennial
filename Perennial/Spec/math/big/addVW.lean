/-
`math/big.addVW`'s spec.
-/
module

public import Perennial.Proof.math.big.Vector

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

/-- Single-word add with a possibly in-place destination. An empty vector returns y. -/
abbrev math.big.addVW.spec : Prop :=
  ∀ (z x : GoSlice) (y : w64) (zs xs : List w64) (dx : DFrac),
    x.len = z.len → (x.ptr = z.ptr → xs = zs) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ otherWords z x xs dx }}
      (App (App (App (Val (@! addVW)) (Val #z)) (Val #x)) (Val #y))
    {{ (c : w64), RET #c; ∃ rs : List w64,
        z ↦* rs ∗ otherWords z x xs dx ∗
        ⌜(zs ≠ [] → uint.Z c ≤ 1) ∧
          natValue rs + radix zs.length * uint.Z c = natValue xs + uint.Z y⌝ }}

end spec

end Perennial
