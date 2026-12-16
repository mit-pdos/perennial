/-
`math/big.addTo`'s spec.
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

/-- Add a shorter magnitude in place, discarding any carry beyond the buffer. -/
abbrev math.big.addTo.spec : Prop :=
  ∀ (z x : GoSlice) (zs xs : List w64) (dq : DFrac), xs.length ≤ zs.length →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dq} xs }}
      (App (App (Val (@! addTo)) (Val #z)) (Val #x))
    {{ RET #(); ∃ rs : List w64, z ↦* rs ∗ x ↦*{dq} xs ∗
        ⌜∃ c : w64, natValue rs + radix rs.length * uint.Z c = natValue zs + natValue xs⌝ }}

end spec

end Perennial
