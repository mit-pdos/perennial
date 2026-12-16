/-
`math/big.nat.mulAddWW`'s spec.
-/
module

public import Perennial.Proof.math.big.Backing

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

/-- Multiply by a word and add a word, normalizing the result. -/
abbrev math.big.nat.mulAddWW.spec : Prop :=
  ∀ (s x : GoSlice) (ws xs : List w64) (d : Option DFrac) (y a : w64),
    sameInput d s x ws xs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ operand d x xs }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mulAddWW")) (Val #x)) (Val #y)) (Val #a))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64,
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ math.big.backing s r ∗ operand d x xs ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * uint.Z y + uint.Z a⌝ }}

end spec

end Perennial
