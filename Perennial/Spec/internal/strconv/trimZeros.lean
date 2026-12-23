/-
`internal.strconv.trimZeros`'s spec.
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

/-- `trimZeros(x)` returns two words (which are not stated: the callers need only that it returns).
-/
abbrev internal.strconv.trimZeros.spec : Prop :=
  ∀ (x : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.internal.strconv }}
      (App (Val (@! trimZeros)) (Val #x))
    {{ (r p : w64), RET (PairV #r #p); True }}

end spec

end Perennial
