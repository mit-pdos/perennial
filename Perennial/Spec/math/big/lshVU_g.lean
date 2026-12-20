/-
`math/big.lshVU_g`'s spec.
-/
module

public import Perennial.Proof.math.big.Shift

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

/-- Shift a nonempty word vector left by between one and 63 bits. -/
abbrev math.big.lshVU_g.spec : Prop :=
  ∀ (z x a : GoSlice) (zs xs extra : List w64) (dq : DFrac) (s : w64),
    x.len = z.len → xs.length = zs.length → 0 < xs.length → 0 < s.toNat ∧ s.toNat < 64 →
    shiftSource (fun i j => j ≤ i) z x a zs xs extra →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ a ↦*{dq} extra }}
      (App (App (App (Val (@! lshVU_g)) (Val #z)) (Val #x)) (Val #s))
    {{ (c : w64), RET #c; ∃ rs : List w64,
        z ↦* rs ∗ a ↦*{dq} extra ∗ ⌜natValue rs + radix zs.length * uint.Z c = natValue xs * 2 ^ s.toNat⌝ }}

end spec

end Perennial
