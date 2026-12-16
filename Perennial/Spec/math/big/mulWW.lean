/-
`math/big.mulWW`'s spec.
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

/-- Full product of two words, high word first. -/
abbrev math.big.mulWW.spec : Prop :=
  ∀ (x y : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big }}
      (App (App (Val (@! mulWW)) (Val #x)) (Val #y))
    {{ (hi lo : w64), RET (PairV #hi #lo);
        ⌜uint.Z lo + 2 ^ 64 * uint.Z hi = uint.Z x * uint.Z y⌝ }}

end spec

end Perennial
