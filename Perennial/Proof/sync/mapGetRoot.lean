/-
The proof of `sync.mapGetRoot` (the Go model of `sync.Map`, `goose/model/overlay/sync/map.go`):
`nr := &mapRoot{}`, then `if m.root.CompareAndSwap(nil, nr) { return nr }; return m.root.Load()`. The
compare-and-swap, under the caller's atomic update (which it does not commit), installs `nr` if the map
is unused, or learns the root already set, which the load then reads (`root` is never `nil` again).
-/
module

public import Perennial.Spec.sync.mapGetRoot
public import Perennial.Spec.sync.atomic.Pointer__CompareAndSwap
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

theorem sync.mapGetRoot.wp_proof
    (wp_CompareAndSwap : sync.atomic.Pointer.CompareAndSwap.spec (GF := GF) (hG := hG))
    (wp_Load : sync.atomic.Pointer.Load.spec (GF := GF) (hG := hG)) :
    sync.mapGetRoot.spec (GF := GF) (hG := hG) := by
  intro m f Q Φ
  iintro #Hinit HAU HΦ
  wp_func_call
  wp_call
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  wp_apply_core (wp_CompareAndSwap (T' := sync.mapRoot) _ (sync.mapRootRef m) null «$r0_ptr») $$ [] [-]
  · iPkgInit
  iapply (sync.mapAU_root_cas m «$r0_ptr» f Q _ Hnn) $$ HAU head
  iintro %v %Hr' #Hr HAU
  by_cases hv : v = null
  · subst hv
    simp only [↓reduceIte] at Hr' ⊢
    simp only [_root_.decide_true]
    wp_auto
    iapply HΦ $$ %«$r0_ptr» %Hr' Hr HAU
  · simp only [hv, ↓reduceIte] at Hr' ⊢
    simp only [decide_false]
    wp_auto
    wp_apply_core (wp_Load (T' := sync.mapRoot) _ (sync.mapRootRef m) DFrac.discard) $$ [] [-]
    · iPkgInit
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    inext
    iexists v
    iframe Hr
    iintro -
    imod Hmask with -
    imodintro
    wp_auto
    iapply HΦ $$ %v %Hr' Hr HAU

end proof

end Perennial
