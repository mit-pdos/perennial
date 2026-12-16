/-
`sync.(*Map).Delete`'s spec, for a string key, over its Go model (`goose/model/overlay/sync/map.go`).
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

/-- `m.Delete(k)` for a string key `k`: logically atomic, at its linearization point `k` leaves the
map's contents. -/
abbrev sync.Map.Delete.spec : Prop :=
  ∀ (m : Loc) (k : GoString) (Φ : val → IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync -∗
  (AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
    <{ sync.ownMap (hG := hG) m (M.delete k), COMM Φ #() }>) -∗
  WP (App (Val (m @!! go.GoType.PointerType sync.Map.ty @!! go!"Delete"))
    (Val #(sync.mapStrKey k))) {{ Φ }}

end spec

end Perennial
