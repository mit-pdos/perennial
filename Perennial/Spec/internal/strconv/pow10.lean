/-
`internal.strconv.pow10`'s spec.
-/
module

public import Perennial.Proof.internal.strconv.FtoaBasics

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- `pow10(e)` of an exponent of the table (`-348` to `347`): its entry (which is not stated),
the binary exponent `1 + ⌊e * log2 10⌋`, and `true`. -/
abbrev internal.strconv.pow10.spec : Prop :=
  ∀ (e : w64), powOk e →
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (Val (@! pow10)) (Val #e))
    {{ (r : uint128), RET (PairV (PairV #r #(W64 1 + log2_10 e)) #true); True }}

end spec

end Perennial
