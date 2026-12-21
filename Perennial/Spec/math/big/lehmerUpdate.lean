/-
`math/big.lehmerUpdate`'s spec.
-/
module

public import Perennial.Proof.math.big.SignedWords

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

/-- Apply the signed two-row transformation to either the GCD operands or their coefficients.
The two scratch integers may contain signed zero after the products. -/
abbrev math.big.lehmerUpdate.spec : Prop :=
  ∀ (a b q r : Loc) (x y u v : _root_.Int) (u0 u1 v0 v1 : w64) (even : Bool),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt a x ∗ ownInt b y ∗
        signedInt q u ∗ signedInt r v }}
      (App (App (App (App (App (App (App (App (App (Val (@! lehmerUpdate)) (Val #a))
        (Val #b)) (Val #q)) (Val #r)) (Val #u0)) (Val #u1)) (Val #v0)) (Val #v1)) (Val #even))
    {{ RET #(); ownInt a (x * signedWord (!even) u0 + y * signedWord even v0) ∗
        ownInt b (y * signedWord (!even) v1 + x * signedWord even u1) ∗
        signedInt q (y * signedWord even v0) ∗ signedInt r (x * signedWord even u1) }}

end spec

end Perennial
