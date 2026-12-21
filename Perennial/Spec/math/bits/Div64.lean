/-
`math.bits.Div64`'s spec.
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

/-- Divide the unsigned double word (hi, lo) by y. The high word must be
smaller than y to exclude division by zero and quotient overflow. -/
abbrev math.bits.Div64.spec : Prop :=
  ∀ (hi lo y : w64), uint.Z hi < uint.Z y →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (App (App (Val (@! Div64)) (Val #hi)) (Val #lo)) (Val #y))
    {{ (q r : w64), RET (PairV #q #r);
        ⌜uint.Z hi * 2^64 + uint.Z lo = uint.Z q * uint.Z y + uint.Z r ∧ uint.Z r < uint.Z y⌝ }}

end spec

end Perennial
