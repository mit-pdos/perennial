/-
The proof of `sync.(*Map).Delete` at a string key, over the translated body of its Go model
(`goose/model/overlay/sync/map.go`): `r := mapGetRoot(m); h := r.head.Load(); mapCheckKey(key)`, then
`for !r.head.CompareAndSwap(h, &mapEntry{key: key, deleted: true, next: h}) { h = r.head.Load() }`.
It takes effect at the compare-and-swap that succeeds, where the atomic update commits with `M` without
`k` (the deletion heads the list); `mapGetRoot`, a load or a failed compare-and-swap leaves it uncommitted.
-/
module

public import Perennial.Spec.sync.Map__Delete
public import Perennial.Spec.sync.mapGetRoot
public import Perennial.Spec.sync.mapCheckKey
public import Perennial.Spec.sync.atomic.Pointer__Load
public import Perennial.Spec.sync.atomic.Pointer__CompareAndSwap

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

theorem sync.Map.Delete.wp_proof
    (wp_mapGetRoot : sync.mapGetRoot.spec (GF := GF) (hG := hG))
    (wp_Load : sync.atomic.Pointer.Load.spec (GF := GF) (hG := hG))
    (wp_mapCheckKey : sync.mapCheckKey.spec (GF := GF) (hG := hG))
    (wp_CompareAndSwap : sync.atomic.Pointer.CompareAndSwap.spec (GF := GF) (hG := hG)) :
    sync.Map.Delete.spec (GF := GF) (hG := hG) := by
  intro m k Φ
  iintro #Hinit HAU
  rw [method_unfold]
  wp_call
  wp_auto
  wp_apply_core (wp_mapGetRoot m (fun M => M.delete k) (fun _ => Φ #())) $$ [] [HAU] [-]
  · iexact Hinit
  · iexact HAU
  iintro %r %Hr #Hr HAU
  wp_auto
  wp_apply_core (wp_Load (T' := sync.mapEntry) _ (sync.mapHeadRef r) (DFrac.own 1)) $$ [] [-]
  · iPkgInit
  iapply (sync.mapAU_head_load_abort m r (fun M => M.delete k) (fun _ => Φ #()) _ Hr) $$ Hr HAU
  iintro %h HAU
  wp_auto
  wp_apply wp_mapCheckKey
  ihave HI : (∃ h : Loc, "h" ∷ h_ptr ↦ h ∗
      "HAU" ∷ (AU <{ ∃∃ (M : GMap GoString GoInterface), sync.ownMap (hG := hG) m M }> @ ⊤, ∅
        <{ sync.ownMap (hG := hG) m (M.delete k), COMM Φ #() }>) : IProp GF) $$ [h HAU]
  · iexists h
    iframe
  wp_for HI
  ipersist «$a1»
  wp_apply_core (wp_CompareAndSwap (T' := sync.mapEntry) _ (sync.mapHeadRef r) h «$a1_ptr») $$ [] [-]
  · iPkgInit
  iapply (sync.mapAU_head_cas m r h «$a1_ptr» ⟨k, interface.nil, true⟩ (fun M => M.delete k)
    (fun es => by simp [sync.mapDenote]) (fun _ => Φ #()) _ Hr) $$ Hr HAU
  · simp only [sync.mapEntVal]
    iexact «$a1»
  · iintro %M HΦ
    simp only [_root_.decide_true]
    wp_auto
    simp only [intoVal_eq_iff, Bool.false_eq_true, decide_false, _root_.decide_true, ↓reduceIte]
    wp_auto
    iexact HΦ
  · iintro HAU %h' %Hne
    simp only [Hne, decide_false]
    wp_auto
    simp only [_root_.decide_true, ↓reduceIte]
    wp_auto
    wp_apply_core (wp_Load (T' := sync.mapEntry) _ (sync.mapHeadRef r) (DFrac.own 1)) $$ [] [-]
    · iPkgInit
    iapply (sync.mapAU_head_load_abort m r (fun M => M.delete k) (fun _ => Φ #()) _ Hr) $$ Hr HAU
    iintro %h'' HAU
    wp_auto
    wp_for_post
    iframe
    iexists h''
    iframe

end proof

end Perennial
