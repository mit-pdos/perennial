/-
`log.New`'s spec.
-/
module

public import Perennial.Proof.log.Base

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

/-- `log.New(out, prefix, flag)` returns a new `*Logger`, not `nil`, owned by the caller
(`ownLoggerDiscard`), which discards what it is given to log if `out` is `io.Discard`
(`log.isDiscardWriter`). It does not fail, whatever `out` is (`SetOutput` compares it with
`io.Discard`, which never panics: `Discard`'s dynamic type, `io.discard`, is comparable). -/
abbrev log.New.spec : Prop :=
  ∀ (out : GoInterface) (pfx : GoString) (flag : w64),
    {{ isPkgInit (PROP := IProp GF) pkg_id.log }}
      (App (App (App (Val (@! log.New)) (Val #out)) (Val #pfx)) (Val #flag))
    {{ (l : Loc), RET #l; ⌜l ≠ null⌝ ∗
        log.ownLoggerDiscard l (log.isDiscardWriter out) }}

end spec

end Perennial
