/-
`math.normalize`'s spec.
-/
module

public import Perennial.Proof.math.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

def math.needsNormalization (x : w64) : Bool :=
  let a := x &&& ~~~(W64 9223372036854775808)
  float64Leb a (W64 4503599627370496) && !float64Eq a (W64 4503599627370496)

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.Assumptions]

/-- Normal inputs keep their bits and need no exponent adjustment. -/
abbrev math.normalize.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! normalize)) (Val #x))
    {{ (y e : w64), RET (PairV #y #e); ⌜math.needsNormalization x = false → y = x ∧ e = W64 0⌝ }}

end spec

end Perennial
