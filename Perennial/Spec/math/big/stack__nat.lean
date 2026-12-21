/-
`math/big.stack.nat`'s spec.
-/
module

public import Perennial.Proof.math.big.Scratch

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

/-- Allocate scratch space while preserving live words across a possible reallocation. -/
abbrev math.big.stack.nat.spec : Prop :=
  ∀ (p : Loc) (s : GoSlice) (ws : List w64) (n : w64), 0 ≤ sint.Z n → sint.Z n + 3 < 2 ^ 63 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackTop p s ∗ s ↦* ws }}
      (App (Val (p @!! go.GoType.PointerType stack.ty @!! go!"nat")) (Val #n))
    {{ (r : GoSlice), RET #r; ∃ (vs : List w64) (b : GoSlice),
        r ↦* vs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜r.len = n ∧ r.cap = n ∧ 0 ≤ sint.Z s.len ∧
          sint.Z s.len + sint.Z n ≤ sint.Z b.len ∧ sint.Z b.len ≤ sint.Z s.len + sint.Z n + 3⌝ ∗
        stackTop p b ∗ s ↦* ws ∗ stackExtra s b r }}

end spec

end Perennial
