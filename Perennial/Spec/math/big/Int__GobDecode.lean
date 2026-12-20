/-
`math/big.(*Int).GobDecode`'s spec.
-/
module

public import Perennial.Proof.math.big.Gob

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

/-- Decode a signed gob integer. An unsupported version preserves the receiver. -/
abbrev math.big.Int.GobDecode.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (b : GoSlice) (bs : List w8) (dq : DFrac),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.ownInt p x ∗ b ↦*{dq} bs }}
      (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"GobDecode")) (Val #b))
    {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
        (match math.big.gobValue bs with
        | none => iprop(⌜err ≠ interface.nil⌝ ∗ math.big.ownInt p x)
        | some (neg, mag) => iprop(⌜err = interface.nil⌝ ∗ math.big.ownGobValue p neg mag)) }}

end spec

end Perennial
