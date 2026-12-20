/-
`math/big.reciprocalWord`'s spec.
-/
module

public import Perennial.Proof.math.big.Reciprocal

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

/-- The reciprocal of the normalized divisor, with the leading word omitted. -/
abbrev math.big.reciprocalWord.spec : Prop :=
  ∀ (x : w64), 0 < uint.Z x →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big }}
      (App (Val (@! reciprocalWord)) (Val #x))
    {{ (m : w64), RET #m; ⌜reciprocal x m⌝ }}

end spec

end Perennial
