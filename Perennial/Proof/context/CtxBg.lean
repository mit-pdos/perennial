/-
Contexts that are never done, built by `WithValue` over an empty context: `ctxBg c` (persistent),
`c` is `Background()`, `TODO()`, or a chain of `*valueCtx`s over one, each with its three fields
(`Context`, `key`, `val`) read-only, as `WithValue` builds them (`context.WithValue.spec`). Such a
context's `Done()` is `nil` (each `*valueCtx` promotes its parent's) and it has no deadline, so it
is a `nilDoneCtx` (`ctxBg_nilDone`), hence an `isParentCtx` (`isParentCtx_ctxBg`), with
`deadlineSpec c none` (`ctxBg_deadline`): what `wp_WithCancel_ctxBg` (`WithCancelGen.lean`,
`Results.lean`) needs of its parent. `ctxBgN n c`: the same, at most `n` `*valueCtx`s deep.
Introduced by `ctxBg_background`, `ctxBg_todo`, `ctxBg_valueCtx`.
-/
module

public import Perennial.Proof.context.BackgroundCtx
public import Perennial.Proof.context.ValueCtxContext

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- See the file header. -/
def ctxBgN : Nat → GoInterfaceOk → IProp GF
  | 0, c => iprop(⌜c = backgroundCtxVal ∨ c = todoCtxVal⌝)
  | n + 1, c => iprop(⌜c = backgroundCtxVal ∨ c = todoCtxVal⌝ ∨
      ∃ (q : Loc) (parent key : GoInterfaceOk) (v : GoInterface),
        ⌜c = interface.mk (go.GoType.PointerType context.valueCtx.ty) #q⌝ ∗
        structFieldRef context.valueCtx go!"Context" q ↦□ (interface.ok parent : GoInterface) ∗
        structFieldRef context.valueCtx go!"key" q ↦□ (interface.ok key : GoInterface) ∗
        structFieldRef context.valueCtx go!"val" q ↦□ v ∗ ctxBgN n parent)

instance ctxBgN_persistent (n : Nat) (c : GoInterfaceOk) : Persistent (ctxBgN (GF := GF) n c) := by
  induction n generalizing c with
  | zero => unfold ctxBgN; infer_instance
  | succ n ih => unfold ctxBgN; infer_instance

/-- See the file header. -/
def ctxBg (c : GoInterfaceOk) : IProp GF := iprop(∃ n, ctxBgN n c)

instance ctxBg_persistent (c : GoInterfaceOk) : Persistent (ctxBg (GF := GF) c) := by
  unfold ctxBg; infer_instance

end defs

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- **A `*valueCtx` over a context that is never done is never done** (`Done` is promoted). -/
theorem nilDoneCtx_valueCtx (q : Loc) (p : GoInterfaceOk) :
    vctxField q ↦□ (interface.ok p : GoInterface) ∗ nilDoneCtx (GF := GF) p ⊢
      nilDoneCtx (interface.mk (go.GoType.PointerType valueCtx.ty) #q) := by
  iintro ⟨#Hf, #Hnd⟩
  unfold nilDoneCtx
  icases Hnd with ⟨-, #HDone⟩
  isplitl []
  · ipureintro; exact ptrValueCtx_ne_stopCtx
  imodintro
  iintro %Φ HΦ
  iapply wp_valueCtx_Done q p $$ Hf
  iapply HDone $$ HΦ

/-- A `*valueCtx` has its parent's deadline (`Deadline` is promoted). -/
theorem deadlineSpec_valueCtx (q : Loc) (p : GoInterfaceOk) (dl : Option time.Time) :
    vctxField q ↦□ (interface.ok p : GoInterface) ∗ deadlineSpec (GF := GF) p dl ⊢
      deadlineSpec (interface.mk (go.GoType.PointerType valueCtx.ty) #q) dl := by
  iintro ⟨#Hf, #Hdl⟩
  unfold deadlineSpec
  imodintro
  iintro %Φ - HΦ
  iapply wp_valueCtx_Deadline q p $$ Hf
  iapply Hdl $$ [] HΦ
  itrivial

/-- **A `ctxBgN` context is never done and has no deadline.** -/
theorem ctxBgN_nilDone_deadline (n : Nat) (c : GoInterfaceOk) :
    ctxBgN (GF := GF) n c ⊢ nilDoneCtx c ∗ deadlineSpec c none := by
  induction n generalizing c with
  | zero =>
    unfold ctxBgN
    iintro %h
    rcases h with h | h <;> subst h
    · isplitl []
      · iapply nilDoneCtx_background
      · iapply deadlineSpec_background
    · isplitl []
      · iapply nilDoneCtx_todo
      · iapply deadlineSpec_todo
  | succ n ih =>
    unfold ctxBgN
    iintro #H
    icases H with (%h | ⟨%q, %p, %key, %v, %hc, #Hf, -, -, #Hn⟩)
    · rcases h with h | h <;> subst h
      · isplitl []
        · iapply nilDoneCtx_background
        · iapply deadlineSpec_background
      · isplitl []
        · iapply nilDoneCtx_todo
        · iapply deadlineSpec_todo
    · subst hc
      ihave ⟨#Hnd, #Hdl⟩ := ih p $$ Hn
      isplitl []
      · iapply nilDoneCtx_valueCtx q p $$ [$Hf $Hnd]
      · iapply deadlineSpec_valueCtx q p none $$ [$Hf $Hdl]

theorem ctxBg_nilDone (c : GoInterfaceOk) : ctxBg (GF := GF) c ⊢ nilDoneCtx c := by
  iintro #H
  unfold ctxBg
  icases H with ⟨%n, #Hn⟩
  ihave ⟨#Hnd, -⟩ := ctxBgN_nilDone_deadline n c $$ Hn
  iexact Hnd

theorem ctxBg_deadline (c : GoInterfaceOk) : ctxBg (GF := GF) c ⊢ deadlineSpec c none := by
  iintro #H
  unfold ctxBg
  icases H with ⟨%n, #Hn⟩
  ihave ⟨-, #Hdl⟩ := ctxBgN_nilDone_deadline n c $$ Hn
  iexact Hdl

theorem isParentCtx_ctxBg (c : GoInterfaceOk) : ctxBg (GF := GF) c ⊢ isParentCtx c := by
  iintro #H
  iapply isParentCtx_nilDone
  iapply ctxBg_nilDone $$ H

theorem ctxBg_background : ⊢ ctxBg (GF := GF) backgroundCtxVal := by
  unfold ctxBg
  iexists 0
  unfold ctxBgN
  ipureintro; exact Or.inl rfl

theorem ctxBg_todo : ⊢ ctxBg (GF := GF) todoCtxVal := by
  unfold ctxBg
  iexists 0
  unfold ctxBgN
  ipureintro; exact Or.inr rfl

/-- **`WithValue` keeps `ctxBg`**: a `*valueCtx` with its fields (as `WithValue`'s post gives them)
over a `ctxBg` context. -/
theorem ctxBg_valueCtx (q : Loc) (p key : GoInterfaceOk) (v : GoInterface) :
    vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ (interface.ok key : GoInterface) ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗ ctxBg (GF := GF) p ⊢
      ctxBg (interface.mk (go.GoType.PointerType valueCtx.ty) #q) := by
  iintro ⟨#Hf, #Hk, #Hv, #Hp⟩
  unfold ctxBg
  icases Hp with ⟨%n, #Hn⟩
  iexists n + 1
  simp only [ctxBgN]
  iright
  iexists q, p, key, v
  iframe #
  ipureintro; rfl

end proofs

end context

end Perennial
