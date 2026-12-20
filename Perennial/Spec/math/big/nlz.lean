/-
`math/big.nlz`'s spec.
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

/-- Count the left shifts needed to normalize a word for division. -/
abbrev math.big.nlz.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big }}
      (App (Val (@! nlz)) (Val #x))
    {{ (s : w64), RET #s; ⌜(x = 0 ∧ s = W64 64) ∨
        (uint.Z s < 64 ∧ 2 ^ 63 ≤ uint.Z x * 2 ^ uint.nat s ∧ uint.Z x * 2 ^ uint.nat s < 2 ^ 64)⌝ }}

end spec

end Perennial
