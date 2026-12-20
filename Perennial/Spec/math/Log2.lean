/-
`math.Log2`'s spec.
-/
module

public import Perennial.Proof.math.BinaryLog

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- Power-of-two shortcut and rounded reduction through Log on its supported domain. -/
abbrev math.Log2.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! Log2)) (Val #x))
    {{ (y : w64), RET #y; ⌜math.log2Result x y⌝ }}

end spec

end Perennial
