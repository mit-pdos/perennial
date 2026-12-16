/-
`math/big.nat.divBasic`'s spec.
-/
module

public import Perennial.Proof.math.big.LongDivision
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

/-- Long division by a scaled multiword divisor. The quotient buffer may omit a
leading zero digit. Any unused higher words must initially be zero. -/
abbrev math.big.nat.divBasic.spec : Prop :=
  ∀ (p : Loc) (s : GoSlice) (F : IProp GF) (q u v : GoSlice) (qs us vs : List w64) (dq : DFrac),
    scaledDivisor vs → us.length - vs.length ≤ qs.length →
    natValue us < radix qs.length * natValue vs →
    natValue (qs.drop (us.length + 1 - vs.length)) = 0 →
    covers s (iprop(F ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs)) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
        stackTop p s ∗ F ∗ q ↦* qs ∗ u ↦* us ∗ v ↦*{dq} vs }}
      (App (App (App (Val (q @!! nat.ty @!! go!"divBasic")) (Val #p)) (Val #u)) (Val #v))
    {{ RET #(); ∃ (out rem : List w64),
        stackAfter p s ∗ F ∗ q ↦* out ∗ u ↦* rem ∗ v ↦*{dq} vs ∗
        ⌜natValue us = natValue out * natValue vs + natValue rem ∧ natValue rem < natValue vs⌝ }}

end spec

end Perennial
