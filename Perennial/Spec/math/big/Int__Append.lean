/-
`math/big.Int.Append`'s spec.
-/
module

public import Perennial.Spec.math.big.nat__itoa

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

/-- Signed digits in bases 2 through 62 within `textDomain`. A nil receiver gives `<nil>`. -/
abbrev math.big.Int.Append.spec : Prop :=
  ∀ (p : Loc) (x : _root_.Int) (base : w64),
    math.big.textDomain x.natAbs base →
    ∀ (buf : GoSlice) (bs : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ math.big.optionalInt p x ∗
        buf ↦* bs ∗ ownSliceCap w8 buf (DFrac.own 1) }}
      (App (App (Val (p @!! go.GoType.PointerType math.big.Int'.ty @!! go!"Append")) (Val #buf)) (Val #base))
    {{ (r : GoSlice), RET #r; math.big.optionalInt p x ∗
        r ↦* (bs ++ math.big.receiverText p x (sint.nat base)) ∗ ownSliceCap w8 r (DFrac.own 1) }}

end spec

end Perennial
