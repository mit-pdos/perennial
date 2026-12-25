/-
`time.quote`'s spec.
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

/-- `quote(s)` (`format.go`), the quoted form of `s` in an error's message: some string. (It makes a
buffer of capacity `len(s)+2`, which panics if that is no `int`.) -/
abbrev time.quote.spec : Prop :=
  ∀ (s : GoString), s.length + 2 < 2 ^ 63 →
    {{ (True : IProp GF) }}
      (App (Val (@! time.quote)) (Val #s))
    {{ (q : GoString), RET #q; True }}

end spec

end Perennial
