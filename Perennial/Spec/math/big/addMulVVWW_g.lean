/-
`math/big.addMulVVWW_g`'s spec.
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

/-- Multiply a vector by a word and add a word and a vector, returning the carry. -/
abbrev math.big.addMulVVWW_g.spec : Prop :=
  ∀ (z x y : GoSlice) (zs xs ys : List w64) (dx dy : DFrac) (m a : w64),
    x.len = z.len → y.len = z.len →
    (x.ptr = z.ptr → xs = zs) → (y.ptr = z.ptr → ys = zs) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        z ↦* zs ∗ otherWords z x xs dx ∗ otherWords z y ys dy }}
      (App (App (App (App (App (Val (@! addMulVVWW_g)) (Val #z)) (Val #x)) (Val #y)) (Val #m)) (Val #a))
    {{ (c : w64), RET #c; ∃ rs : List w64,
        z ↦* rs ∗ otherWords z x xs dx ∗ otherWords z y ys dy ∗
        ⌜natValue rs + radix zs.length * uint.Z c =
          natValue xs + natValue ys * uint.Z m + uint.Z a⌝ }}

end spec

end Perennial
