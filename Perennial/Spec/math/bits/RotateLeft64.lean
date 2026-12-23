/-
`math.bits.RotateLeft64`'s spec.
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

/-- `RotateLeft64(x, k)` is `x` rotated left by `k mod 64` bits (`k` as a `uint`, so a negative
`k` rotates right). -/
abbrev math.bits.RotateLeft64.spec : Prop :=
  ∀ (x : w64) (k : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.bits }}
      (App (App (Val (@! RotateLeft64)) (Val #x)) (Val #k))
    {{ RET #(x.rotateLeft (k.toNat % 64)); True }}

end spec

end Perennial
