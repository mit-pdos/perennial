/-
`math/big.nat.rsh`'s spec.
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

/-- Shift a normalized magnitude right, allowing the destination to alias the input. -/
abbrev math.big.nat.rsh.spec : Prop :=
  ∀ (s x : GoSlice) (ws xs : List w64) (d : Option DFrac) (u : w64),
    sameInput d s x ws xs → natNormalized xs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ operand d x xs }}
      (App (App (Val (s @!! nat.ty @!! go!"rsh")) (Val #x)) (Val #u))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64,
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing s r ∗ operand d x xs ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs / 2 ^ u.toNat⌝ }}

end spec

end Perennial
