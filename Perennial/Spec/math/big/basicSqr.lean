/-
`math/big.basicSqr`'s spec.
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

/-- Square into a double-width buffer, preserving the input and scratch stack. -/
abbrev math.big.basicSqr.spec : Prop :=
  ∀ (p : Loc) (s : GoSlice) (F : IProp GF) (z x : GoSlice) (zs xs : List w64) (dq : DFrac),
    sint.Z z.len = 2 * sint.Z x.len → 0 < xs.length →
    covers s (iprop(F ∗ z ↦* zs ∗ x ↦*{dq} xs)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        stackTop p s ∗ F ∗ z ↦* zs ∗ x ↦*{dq} xs }}
      (App (App (App (Val (@! basicSqr)) (Val #p)) (Val #z)) (Val #x))
    {{ RET #(); ∃ rs : List w64, stackAfter p s ∗ F ∗ z ↦* rs ∗ x ↦*{dq} xs ∗
        ⌜natValue rs = natValue xs * natValue xs⌝ }}

end spec

end Perennial
