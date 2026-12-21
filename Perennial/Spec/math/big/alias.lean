/-
`math/big.alias`'s spec.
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

/-- Compare the last addresses in the backing arrays of two nonzero-capacity slices. -/
abbrev math.big.alias.spec : Prop :=
  ∀ (x y : GoSlice),
    {{ (iprop(True) : IProp GF) }}
      (App (App (Val (@! «alias»)) (Val #x)) (Val #y))
    {{ RET #(decide (0 < sint.Z x.cap ∧ 0 < sint.Z y.cap ∧
        sliceIndexRef w64 (sint.Z x.cap - 1) x = sliceIndexRef w64 (sint.Z y.cap - 1) y)); True }}

end spec

end Perennial
