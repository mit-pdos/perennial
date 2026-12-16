/-
The proof of `sync.(*Map).Load` at a string key, over the translated body of its Go model
(`goose/model/overlay/sync/map.go`): `r := mapGetRoot(m); h := r.head.Load(); mapCheckKey(key);
return mapLookup(h, key)`. It takes effect at the atomic load of the root's `head`, where the atomic
update commits with the contents unchanged; the list it loaded is immutable, so the lookup returns what
the contents held then.
-/
module

public import Perennial.Spec.sync.Map__Load
public import Perennial.Spec.sync.mapGetRoot
public import Perennial.Spec.sync.mapCheckKey
public import Perennial.Spec.sync.mapLookup
public import Perennial.Spec.sync.atomic.Pointer__Load

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : sync.Assumptions]

theorem sync.Map.Load.wp_proof
    (wp_mapGetRoot : sync.mapGetRoot.spec (GF := GF) (hG := hG))
    (wp_Load : sync.atomic.Pointer.Load.spec (GF := GF) (hG := hG))
    (wp_mapCheckKey : sync.mapCheckKey.spec (GF := GF) (hG := hG))
    (wp_mapLookup : sync.mapLookup.spec (GF := GF) (hG := hG)) :
    sync.Map.Load.spec (GF := GF) (hG := hG) := by
  intro m k Φ
  iintro #Hinit HAU
  rw [method_unfold]
  wp_call
  wp_auto
  wp_apply_core (wp_mapGetRoot m (fun M => M)
    (fun M => Φ (PairV #((M !! k).getD interface.nil) #((M !! k).isSome)))) $$ [] [HAU] [-]
  · iexact Hinit
  · iexact HAU
  iintro %r %Hr #Hr HAU
  wp_auto
  wp_apply_core (wp_Load (T' := sync.mapEntry) _ (sync.mapHeadRef r) (DFrac.own 1)) $$ [] [-]
  · iPkgInit
  iapply (sync.mapAU_head_load_commit m r _ _ Hr) $$ Hr HAU
  iintro %h %es #Hl HΦ
  wp_auto
  wp_apply wp_mapCheckKey
  wp_apply (wp_mapLookup h es k) $$ [$Hl]
  iexact HΦ

end proof

end Perennial
