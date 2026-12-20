/-
`math/big.nat.cmp`'s spec.
-/
module

public import Perennial.Proof.math.big.Base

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

/-- Compare from the most significant word down. Only the longer slice
needs to be normalized, because the length test decides unequal lengths. -/
abbrev math.big.nat.cmp.spec : Prop :=
  ∀ (x y : GoSlice) (xs ys : List w64) (dx dy : DFrac),
    (ys.length < xs.length → natNormalized xs) → (xs.length < ys.length → natNormalized ys) →
    {{ (x ↦*{dx} xs ∗ y ↦*{dy} ys : IProp GF) }}
      (App (Val (x @!! nat.ty @!! go!"cmp")) (Val #y))
    {{ RET #(W64 (natValue xs - natValue ys).sign); x ↦*{dx} xs ∗ y ↦*{dy} ys }}

end spec

end Perennial
