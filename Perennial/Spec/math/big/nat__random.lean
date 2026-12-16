/-
`math/big.nat.random`'s spec.
-/
module

public import Perennial.Proof.math.big.Base
public import Perennial.Proof.math.rand.Base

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

/-- Draw below a positive limit, preserving its words. Aliased storage is discarded. -/
abbrev math.big.nat.random.spec : Prop :=
  ∀ (s x : GoSlice) (xs : List w64) (dq : DFrac) (r : Loc) (n : w64),
    0 < sint.Z x.len → 0 ≤ sint.Z n →
    {{ math.rand.ownLocalRand (GF := GF) r ∗ x ↦*{dq} xs ∗
        (if 0 < sint.Z s.cap ∧ 0 < sint.Z x.cap ∧
            sliceIndexRef w64 (sint.Z s.cap - 1) s = sliceIndexRef w64 (sint.Z x.cap - 1) x
          then iprop(True) else iprop(∃ ws : List w64, s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1))) }}
      (App (App (App (Val (s @!! nat.ty @!! go!"random")) (Val #r)) (Val #x)) (Val #n))
    {{ (z : GoSlice), RET #z; math.rand.ownLocalRand r ∗ x ↦*{dq} xs ∗ ∃ zs : List w64,
        z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗
        ⌜natNormalized zs ∧ natValue zs < natValue xs⌝ }}

end spec

end Perennial
