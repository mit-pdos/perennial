/-
Results of `time` derived from the linked ones: `Time.wp_UnixNano'` (the old name of
`UnixNano`'s spec), and the two cases of `Timer.Stop`'s spec
(`Timer.wp_Stop_timer` for a `NewTimer` timer, `Timer.wp_Stop_func` for an `AfterFunc` one).
-/
module

public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace time

section results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `Time.UnixNano()` (`UnixNano`'s one spec, `Time.wp_UnixNano`, under its old name). -/
theorem Time.wp_UnixNano' (t : time.Time) :
    {{ (True : IProp GF) }}
      (App (Val (t @!! time.Time.ty @!! go!"UnixNano")) (Val #()))
    {{ (x : w64), RET #x; True }} :=
  Time.wp_UnixNano t

end results

section chan_results
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

/-- `(*Timer).Stop()` for a timer made by `NewTimer` (`isTimer`): some `bool` (`Timer.wp_Stop`'s
first case). -/
theorem Timer.wp_Stop_timer (t ch : Loc) (γ : ChanNames) :
    {{ isTimer (GF := GF) t ch γ }}
      (App (Val (t @!! go.GoType.PointerType time.Timer.ty @!! go!"Stop")) (Val #()))
    {{ (b : Bool), RET #b; True }} := by
  iintro %Φ #Ht HΦ
  wp_apply Timer.wp_Stop t $$ [] as %b -
  · ileft; iexists ch, γ; iexact Ht
  iapply HΦ
  itrivial

/-- `(*Timer).Stop()` for a timer made by `AfterFunc` (`isFuncTimer`): some `bool`
(`Timer.wp_Stop`'s second case, see its docstring). -/
theorem Timer.wp_Stop_func (t : Loc) :
    {{ isFuncTimer (GF := GF) t }}
      (App (Val (t @!! go.GoType.PointerType time.Timer.ty @!! go!"Stop")) (Val #()))
    {{ (b : Bool), RET #b; True }} := by
  iintro %Φ #Ht HΦ
  wp_apply Timer.wp_Stop t $$ [] as %b -
  · iright; iexact Ht
  iapply HΦ
  itrivial

end chan_results

end time

end Perennial
