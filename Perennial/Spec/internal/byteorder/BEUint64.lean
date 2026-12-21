/-
`internal/byteorder.BEUint64`'s spec.
-/
module

public import Perennial.Proof.internal.byteorder.Base

@[expose] public section

set_option maxHeartbeats 400000

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.byteorder.Assumptions]

abbrev internal.byteorder.BEUint64.spec : Prop :=
  ∀ (b : GoSlice) (bs rem : List w8) (dq : DFrac),
  bs.length = 8 →
  {{ (b ↦*{dq} (bs ++ rem) : IProp GF) }}
    (App (Val (@! internal.byteorder.BEUint64)) (Val #b))
  {{ RET #(leToU64 bs.reverse); b ↦*{dq} (bs ++ rem) }}

end spec

end Perennial
