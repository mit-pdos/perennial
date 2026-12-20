/-
`sync.mapGetRoot`'s spec (the Go model of `sync.Map`, `goose/model/overlay/sync/map.go`).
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

/-- `mapGetRoot(m)`, called under the atomic update of a method of the map at `m` (`f` its change to the
contents, `Q M` what it gives at its linearization point), returns the map's root `r`, installing it if
the map is unused, without committing the update: `r` is not `nil` and is the map's root for good
(`root`'s persistent points-to). -/
abbrev sync.mapGetRoot.spec : Prop :=
  ∀ (m : Loc) (f : GMap GoString GoInterface → GMap GoString GoInterface)
    (Q : GMap GoString GoInterface → IProp GF) (Φ : val → IProp GF),
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.sync -∗
  (AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
    <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗
  (∀ r : Loc, ⌜r ≠ null⌝ -∗
    sync.atomic.ownPointer (GF := GF) (T' := sync.mapRoot) (sync.mapRootRef m) DFrac.discard r -∗
    (AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
    <{ sync.ownMap (hG := hG) m (f M), COMM Q M }>) -∗ Φ #r) -∗
  WP (App (Val (@! sync.mapGetRoot)) (Val #m)) {{ Φ }}

end spec

end Perennial
