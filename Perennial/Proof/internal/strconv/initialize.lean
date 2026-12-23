/-
The proof of `internal.strconv.initialize'`.
-/
module

public import Perennial.Spec.internal.strconv.initialize
public import Perennial.Spec.math.bits.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

theorem internal.strconv.pow10Tab_persist (tab : GoArray internal.strconv.uint128 696) :
    (globalAddr internal.strconv.pow10Tab ↦ tab ∗ ⌜tab.arr.length = 696⌝ : IProp GF) ⊢
      |==> ∃ tab : GoArray internal.strconv.uint128 696,
        globalAddr internal.strconv.pow10Tab ↦□ tab ∗ ⌜tab.arr.length = 696⌝ := by
  iintro ⟨H, %h⟩
  ipersist H
  imodintro
  iexists tab
  iframe H
  ipureintro; exact h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem internal.strconv.initialize'.wp_proof
    (wp_bits_initialize : math.bits.initialize'.spec (GF := GF) (hG := hG)) :
    internal.strconv.initialize'.spec (GF := GF) (hG := hG) := by
  intro get_is_pkg_init Hinit
  wp_start as Hown
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply wp_GlobalAlloc (V := GoArray internal.strconv.uint128 _) internal.strconv.pow10Tab
    (go.ArrayType _ internal.strconv.uint128.ty) as Htab
  repeat (first
    | wp_apply wp_GlobalAlloc (V := GoArray w64 _) _ (go.ArrayType _ go.uint64) as _
    | wp_apply wp_GlobalAlloc (V := GoArray (GoArray w64 _) _) _
        (go.ArrayType _ (go.ArrayType _ go.uint64)) as _)
  wp_apply wp_GlobalAlloc (V := internal.strconv.floatInfo) internal.strconv.float64info
    internal.strconv.floatInfo.ty as Hf64
  wp_apply wp_GlobalAlloc (V := internal.strconv.floatInfo) internal.strconv.float32info
    internal.strconv.floatInfo.ty as _
  repeat wp_apply wp_GlobalAlloc (V := GoSlice) _ (go.SliceType _) as _
  wp_apply wp_GlobalAlloc (V := Bool) internal.strconv.optimize go.bool as Hopt
  wp_apply wp_bits_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Hbits⟩
  -- the last store ends the initializer: keep an update to make the cells persistent afterwards
  iapply wp_fupd
  -- the variables' initializers: `optimize`, then the constant tables
  repeat (first
    | (wp_apply wp_slice_literal (V := w64) (t := go.int) _
       isplitr
       · ipureintro; rfl
       iintro %_ ⟨_, _⟩)
    | (wp_apply wp_slice_literal (V := w64) (t := go.float64) _
       isplitr
       · ipureintro; rfl
       iintro %_ ⟨_, _⟩)
    | (wp_apply wp_slice_literal (V := w32) (t := go.float32) _
       isplitr
       · ipureintro; rfl
       iintro %_ ⟨_, _⟩)
    | (wp_apply wp_slice_literal (V := internal.strconv.leftCheat) (t := internal.strconv.leftCheat.ty) _
       isplitr
       · ipureintro; rfl
       iintro %_ ⟨_, _⟩)
    | wp_auto)
  imod internal.strconv.pow10Tab_persist _ $$ [Htab] with #Htab
  · iframe Htab
    ipureintro; simp
  ipersist Hopt
  ipersist Hf64
  imodintro
  isplitr
  · ipureintro; exact isPanic_intoVal ()
  iframe Hown
  is_pkg_init_finish
  imodintro
  iunfold internal.strconv.isInit
  iframe Hopt Hf64 Htab

end proof

end Perennial
