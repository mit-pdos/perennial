/-
`math/big.nat.make`'s spec.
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

/-- Reslicing within capacity needs only the header. A larger request
allocates new storage without accessing the old words. -/
abbrev math.big.nat.make.spec : Prop :=
  ∀ (s : GoSlice) (n : w64),
    0 ≤ sint.Z n → (sint.Z n ≤ sint.Z s.cap ∨ sint.Z n + 4 < 2 ^ 63) →
    {{ (iprop(True) : IProp GF) }}
      (App (Val (s @!! nat.ty @!! go!"make")) (Val #n))
    {{ (r : GoSlice), RET #r;
      if sint.Z n ≤ sint.Z s.cap then iprop(⌜r = slice.slice s w64 (W64 0) n⌝)
      else iprop(∃ vs : List w64, r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ ⌜r.len = n⌝) }}

end spec

end Perennial
