/-
`math/big.mulAddWWW_g`'s spec.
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

/-- Full double-word product plus a single-word addend. -/
abbrev math.big.mulAddWWW_g.spec : Prop :=
  ∀ (x y a : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big }}
      (App (App (App (Val (@! mulAddWWW_g)) (Val #x)) (Val #y)) (Val #a))
    {{ (hi lo : w64), RET (PairV #hi #lo);
        ⌜uint.Z lo + 2 ^ 64 * uint.Z hi = uint.Z x * uint.Z y + uint.Z a⌝ }}

end spec

end Perennial
