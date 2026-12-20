/-
`math/big.nat.divW`'s spec.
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

/-- Divide by a nonzero word, returning the normalized quotient and the remainder. -/
abbrev math.big.nat.divW.spec : Prop :=
  ∀ (s x : GoSlice) (ws xs : List w64) (d : Option DFrac) (y : w64),
    sameInput d s x ws xs → natNormalized xs → 0 < uint.Z y →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ operand d x xs }}
      (App (App (Val (s @!! nat.ty @!! go!"divW")) (Val #x)) (Val #y))
    {{ (q : GoSlice) (r : w64), RET (PairV #q #r); ∃ qs : List w64,
        q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ backing s q ∗ operand d x xs ∗
        ⌜natNormalized qs ∧ natValue xs = natValue qs * uint.Z y + uint.Z r ∧ uint.Z r < uint.Z y⌝ }}

end spec

end Perennial
