/-
`math/big.bigEndianWord`'s spec.
-/
module

public import Perennial.Proof.math.big.Bytes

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

/-- Decode a full eight-byte word in big-endian order. -/
abbrev math.big.bigEndianWord.spec : Prop :=
  ∀ (s : GoSlice) (bs : List w8) (dq : DFrac), bs.length = 8 →
    {{ (s ↦*{dq} bs : IProp GF) }}
      (App (Val (@! bigEndianWord)) (Val #s))
    {{ (w : w64), RET #w; s ↦*{dq} bs ∗ ⌜uint.Z w = byteValue bs⌝ }}

end spec

end Perennial
