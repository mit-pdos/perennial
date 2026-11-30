/-
`bytes.HasPrefix`'s spec.
-/
module

public import Perennial.Proof.bytes.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

/-- `bytes.HasPrefix(s, prefix)`: whether `s` begins with `prefix`; both slices are only read. -/
abbrev bytes.HasPrefix.spec : Prop :=
  ∀ (s pre : GoSlice) (ds dp : DFrac) (bs ps : List w8),
    {{ isPkgInit (PROP := IProp GF) pkg_id.bytes ∗ s ↦*{ds} bs ∗ pre ↦*{dp} ps }}
      (App (App (Val (@! HasPrefix)) (Val #s)) (Val #pre))
    {{ RET #(decide (ps <+: bs)); s ↦*{ds} bs ∗ pre ↦*{dp} ps }}

end spec

end Perennial
