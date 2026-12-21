/-
`math/big.nat.subMod2N`'s spec.
-/
module
public import Perennial.Proof.math.big.Backing

public import Perennial.Proof.math.big.Operand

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

/-- The in-place subtraction in the even-modulus CRT step. The first
operand is already reduced. The second can be larger than the modulus. -/
abbrev math.big.nat.subMod2N.spec : Prop :=
  ∀ (x y : GoSlice) (xs ys : List w64) (n : w64),
    natNormalized xs → natNormalized ys → n.toNat + 63 < 2^64 → natValue xs < 2^n.toNat →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗ y ↦* ys ∗ ownSliceCap w64 y (DFrac.own 1) }}
      (App (App (App (Val (x @!! nat.ty @!! go!"subMod2N")) (Val #x)) (Val #y)) (Val #n))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64,
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ y ↦* ys ∗ ownSliceCap w64 y (DFrac.own 1) ∗
        ⌜natNormalized rs ∧ natValue rs = (natValue xs - natValue ys) % 2^n.toNat⌝ }}

end spec

end Perennial
