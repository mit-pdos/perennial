/-
`sync.mapCheckKey`'s spec (the Go model of `sync.Map`, `goose/model/overlay/sync/map.go`).
-/
module

public import Perennial.Proof.sync.MapDefs

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `mapCheckKey(any(s))` returns: a string is hashable. -/
abbrev sync.mapCheckKey.spec : Prop :=
  ∀ (s : GoString),
    {{ (True : IProp GF) }}
      (App (Val (@! sync.mapCheckKey)) (Val #(sync.mapStrKey s)))
    {{ RET #(); True }}

end spec

end Perennial
