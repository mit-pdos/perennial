/-
`math.bits.LeadingZeros64`'s spec.
-/
module

public import Perennial.Proof.math.bits.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.bits.Assumptions]

/-- `LeadingZeros64` counts the leading zero bits. For a nonzero input, shifting
left by that count sets the high bit without losing any bits. -/
abbrev math.bits.LeadingZeros64.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (Val (@! LeadingZeros64)) (Val #x))
    {{ (s : w64), RET #s; ⌜(x = 0 ∧ s = W64 64) ∨
        (uint.Z s < 64 ∧ 2 ^ 63 ≤ uint.Z x * 2 ^ uint.nat s ∧ uint.Z x * 2 ^ uint.nat s < 2 ^ 64)⌝ }}

end spec

end Perennial
