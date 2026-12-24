/-
`time.parseDurationError.Error`'s spec.
-/
module

public import Perennial.Proof.time.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `e.Error()` of a `*parseDurationError`, what `ParseDuration` returns for a text it refuses: some
string. It only reads `e`. (The bound on the text is `quote`'s.) -/
abbrev time.parseDurationError.Error.spec : Prop :=
  ∀ (l : Loc) (e : time.parseDurationError) (dq : DFrac), e.value'.length + 2 < 2 ^ 63 →
    {{ (l ↦{dq} e : IProp GF) }}
      (App (Val (l @!! go.GoType.PointerType time.parseDurationError.ty @!! go!"Error")) (Val #()))
    {{ (s : GoString), RET #s; l ↦{dq} e }}

end spec

end Perennial
