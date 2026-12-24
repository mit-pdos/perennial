/-
The proof of `time.parseDurationError.Error`.
-/
module

public import Perennial.Spec.time.parseDurationError__Error
public import Perennial.Spec.time.quote

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.parseDurationError.Error.wp_proof
    (wp_quote : time.quote.spec (GF := GF) (hG := hG)) :
    time.parseDurationError.Error.spec (GF := GF) (hG := hG) := by
  intro l e dq he
  wp_start as Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  obtain ⟨msg, value⟩ := e
  iStructNamed Hl
  wp_auto
  wp_apply wp_quote value he as %q -
  iapply HΦ
  iapply typedPointsto_combine _ _ _ Hnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

end proof

end Perennial
