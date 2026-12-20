/-
`math/big.mulW`'s spec.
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

/-- Multiply by a signed word. Zero can retain a negative sign. -/
abbrev math.big.mulW.spec : Prop :=
  ∀ (p q : Loc) (z x : _root_.Int) (neg : Bool) (w : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ signedInt q x ∗
        (if p = q then iprop(True) else signedInt p z) }}
      (App (App (App (App (Val (@! mulW)) (Val #p)) (Val #q)) (Val #neg)) (Val #w))
    {{ RET #(); signedInt p (x * signedWord neg w) ∗
        (if p = q then iprop(True) else signedInt q x) }}

end spec

end Perennial
