/-
The proof of `time.initialize'`.
-/
module

public import Perennial.Spec.time.initialize
public import Perennial.Spec.time.runtimeNano
public import Perennial.Spec.errors.initialize
public import Perennial.Spec.errors.New
public import Perennial.Spec.internal.gomodel.initialize
public import Perennial.Spec.sync.atomic.initialize

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

set_option maxHeartbeats 400000 in
theorem time.initialize'.wp_proof
    (wp_errors_initialize : errors.initialize'.spec (GF := GF) (hG := hG))
    (wp_gomodel_initialize : internal.gomodel.initialize'.spec (GF := GF) (hG := hG))
    (wp_atomic_initialize : sync.atomic.initialize'.spec (GF := GF) (hG := hG))
    (wp_New : errors.New.spec (GF := GF) (hG := hG))
    (wp_runtimeNano : time.runtimeNano.spec (GF := GF) (hG := hG)) :
    time.initialize'.spec (GF := GF) (hG := hG) := by
  intro get_is_pkg_init Hinit
  wp_start as Hown
  imod machineClockLb_min (L := hG.goose_localGS) with #Hclk
  iapply wp_package_init (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  repeat (first
    | wp_apply wp_GlobalAlloc (V := w64) startNano go.int64 as Hstart
    | wp_apply wp_GlobalAlloc (V := w64) runtimeClock go.int64 as Hclk
    | wp_apply wp_GlobalAlloc (V := GoArray w64 _) _ (go.ArrayType _ go.int) as _
    | wp_apply wp_GlobalAlloc (V := GoSlice) _ (go.SliceType go.string) as _
    | wp_apply wp_GlobalAlloc (V := GoInterface) errLeadingInt go.error as HerrLeadingInt
    | wp_apply wp_GlobalAlloc (V := GoInterface) _ go.error as _
    | wp_apply wp_GlobalAlloc (V := Loc) unitMap (go.MapType go.string go.uint64) as HunitMap
    | wp_apply wp_GlobalAlloc (V := Loc) Local (go.PointerType Location.ty) as HLocal
    | wp_apply wp_GlobalAlloc (V := Loc) UTC (go.PointerType Location.ty) as HUTC
    | wp_apply wp_GlobalAlloc (V := Loc) _ (go.PointerType Location.ty) as _
    | wp_apply wp_GlobalAlloc (V := Location) _ Location.ty as _)
  wp_apply wp_atomic_initialize _ Hinit.2.2.2.1 $$ Hown as ⟨Hown, #Hatomic⟩
  wp_apply wp_gomodel_initialize _ Hinit.2.2.1 $$ Hown as ⟨Hown, #Hgomodel⟩
  wp_apply wp_errors_initialize _ Hinit.2.1 $$ Hown as ⟨Hown, #Herrors⟩
  -- the runtime clock: the global `runtimeClock`, a zero `int64`, in its invariant
  imod mono_nat_own_alloc (GF := GF) (clockEnc (sint.Z (zero_val w64))) with ⟨%γ, Hauth, #Hlb0⟩
  imod inv_alloc clockN ⊤ (clockInv γ) $$ [Hclk Hauth] with #Hinv
  · inext
    iexists (zero_val w64)
    iframe
    ipureintro
    decide
  -- the variables, in Go's initialization order
  repeat (first
    | (wp_apply wp_New as %_ _)
    | (wp_apply wp_slice_literal (V := GoString) _
       isplitr
       · ipureintro; rfl
       iintro %_ ⟨_, _⟩)
    | wp_call
    | wp_auto)
  -- unitMap
  wp_apply (wp_map_make1 (K := GoString) (V := w64)) as %m Hm
  repeat (wp_apply wp_mapInsert $$ Hm as Hm)
  -- startNano = runtimeNano() - 1; Go never writes it again
  wp_apply (wp_runtimeNano _) $$ [$Hclk] as %t ⟨_, %mono, #Hmono, %Ht⟩
  ipersist Hstart
  -- Local = &localLoc (set before startNano, in Go's order); read only from here on (`isInit`)
  ipersist HLocal
  -- UTC = &utcLoc (set just after Local); likewise read only from here on
  ipersist HUTC
  -- what `ParseDuration` reads (both set before `startNano`); Go writes neither again
  ipersist HerrLeadingInt
  ipersist HunitMap
  ipersist Hm
  repeat (first
    | (wp_apply wp_New as %_ _)
    | (wp_apply wp_slice_literal (V := GoString) _
       isplitr
       · ipureintro; rfl
       iintro %_ ⟨_, _⟩)
    | wp_call
    | wp_auto)
  iframe Hown
  is_pkg_init_finish
  imodintro
  unfold isInit
  isplitr
  · iexists _; iexact Hstart
  isplitr
  · iexists _; iexact HLocal
  isplitr
  · iexists _; iexact HUTC
  isplitr
  · unfold clockLb isRuntimeClock
    iexists γ
    isplitr
    · iframe #
    iapply monoNatLbOwn_le _ (by unfold clockEnc; omega) $$ Hlb0
  isplitr
  rotate_left
  · isplitr
    · iexists _
      iframe HunitMap
      unfold unitMapVal
      iexact Hm
    · iexists _; iexact HerrLeadingInt
  -- startNano + 1 is runtimeNano() of the reading `mono`
  ihave #Hany := machineClockLbAny_intro (L := hG.goose_localGS) mono $$ Hmono
  iexists _, mono
  iframe Hstart Hany
  ipureintro
  rw [← Ht.2]
  exact BitVec.sub_add_cancel _ _

end proof

end Perennial
