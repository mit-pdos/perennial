/-
The proof of `log.New`.
-/
module

public import Perennial.Spec.log.New
public import Perennial.Spec.log.Logger__SetOutput
public import Perennial.Spec.log.Logger__SetPrefix
public import Perennial.Spec.log.Logger__SetFlags

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : log.Assumptions]

theorem log.New.wp_proof
    (wp_SetOutput : log.Logger.SetOutput.spec (GF := GF) (hG := hG))
    (wp_SetPrefix : log.Logger.SetPrefix.spec (GF := GF) (hG := hG))
    (wp_SetFlags : log.Logger.SetFlags.spec (GF := GF) (hG := hG)) :
    log.New.spec (GF := GF) (hG := hG) := by
  intro out pfx flag
  wp_start
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  generalize «$r0_ptr» = lg at *
  imod sync.init_Mutex
      iprop(∃ w : GoInterface, typedPointsto (GF := GF) (structFieldRef Logger go!"out" lg) w
        (DFrac.own 1)) ⊤ _ $$ outMu [out] with #Hmu
  · inext
    iexists _
    iexact out
  ihave Hown : log.ownLoggerDiscard lg false $$ [prefix' flag isDiscard]
  · unfold log.ownLoggerDiscard
    iframe Hmu
    isplitl [prefix']
    · iexists null
      rw [sync.atomic.ownPointer_unseal]; unfold sync.atomic.ownPointerDef
      iexact prefix'
    isplitl [flag]
    · iexists (W32 0)
      rw [sync.atomic.ownInt32_unseal]; unfold sync.atomic.ownInt32Def
      rw [show ({ «_#0'» := zero_val _, v' := W32 0 } : sync.atomic.Int32) =
        (zero_val Logger).flag' from rfl]
      iexact flag
    · rw [sync.atomic.ownBool_unseal]; unfold sync.atomic.ownBoolDef
      rw [show ({ «_#0'» := zero_val _, v' := sync.atomic.b32w false } : sync.atomic.Bool') =
        (zero_val Logger).isDiscard' from rfl]
      iexact isDiscard
  ihave Hown := log.ownLoggerDiscard_ownLogger lg false $$ Hown
  wp_apply wp_SetOutput $$ [$Hown] as Hown
  wp_apply wp_SetPrefix $$ [$Hown] as Hown
  wp_apply wp_SetFlags $$ [$Hown] as Hown
  iapply HΦ
  iframe Hown
  ipureintro
  exact Hnn

end proof

end Perennial
