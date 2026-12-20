/-
`math/big.lehmerSimulate`'s spec.
-/
module

public import Perennial.Proof.math.big.Lehmer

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

/-- A nonzero v0 certifies a unimodular reduction of the full operands. -/
abbrev math.big.lehmerSimulate.spec : Prop :=
  ∀ (p q : Loc) (x y : _root_.Int), y ≤ x → 2^64 ≤ y →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ ownInt q y }}
      (App (App (Val (@! lehmerSimulate)) (Val #p)) (Val #q))
    {{ (u0 u1 v0 v1 : w64) (even : Bool), RET (PairV (PairV (PairV (PairV #u0 #u1) #v0) #v1) #even);
        ownInt p x ∗ ownInt q y ∗ ⌜v0 ≠ W64 0 →
          LehmerReduction x y (uint.Z u0) (uint.Z u1) (uint.Z v0) (uint.Z v1) even⌝ }}

end spec

end Perennial
