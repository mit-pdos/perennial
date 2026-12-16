/-
`sync.mapLookup`'s spec (the Go model of `sync.Map`, `goose/model/overlay/sync/map.go`).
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

/-- `mapLookup(h, any(k))` on the list `es` from `h`: `k`'s value in the contents `es` denotes, or
`nil, false`. -/
abbrev sync.mapLookup.spec : Prop :=
  ∀ (h : Loc) (es : List sync.MapEnt) (k : GoString),
    {{ sync.mapList (GF := GF) h es }}
      (App (App (Val (@! sync.mapLookup)) (Val #h)) (Val #(sync.mapStrKey k)))
    {{ RET (PairV #((sync.mapDenote es !! k).getD interface.nil) #((sync.mapDenote es !! k).isSome)); True }}

end spec

end Perennial
