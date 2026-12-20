/-
`sync.(*Map).Store`'s spec, for a string key, over its Go model (`goose/model/overlay/sync/map.go`).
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
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `m.Store(k, v)` for a string key `k`: logically atomic, at its linearization point the map's
contents become `M[k := v]`. -/
abbrev sync.Map.Store.spec : Prop :=
  ∀ (m : Loc) (k : GoString) (v : GoInterface) (Φ : val → IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync -∗
  (AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
    <{ sync.ownMap (hG := hG) m (M.insert k v), COMM Φ #() }>) -∗
  WP (App (App (Val (m @!! go.GoType.PointerType sync.Map.ty @!! go!"Store"))
    (Val #(sync.mapStrKey k))) (Val #v)) {{ Φ }}

end spec

end Perennial
