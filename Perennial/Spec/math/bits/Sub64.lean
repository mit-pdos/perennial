/-
`math.bits.Sub64`'s spec.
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

/-- Exact unsigned sub with a one-bit borrow in and out. -/
abbrev math.bits.Sub64.spec : Prop :=
  ∀ (x y c : w64), uint.Z c ≤ 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (App (App (Val (@! Sub64)) (Val #x)) (Val #y)) (Val #c))
    {{ (r f : w64), RET (PairV #r #f);
        ⌜uint.Z f ≤ 1 ∧ uint.Z r - 2 ^ 64 * uint.Z f = uint.Z x - uint.Z y - uint.Z c⌝ }}

end spec

end Perennial
