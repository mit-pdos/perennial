/-
Usage test of `isParentCtx`'s `nilDoneCtx` case (`CtxBg.lean`): `WithCancel` of a chain of
`*valueCtx`s over `Background()` (what net/http's `conn.serve` cancels:
`WithCancel(WithValue(WithValue(Background(), k1, v1), k2, v2))`), stated as a client states it
(Done proposition `True`, no `ctxValueFrom`), proved from the linked `wp_WithCancel_ctxBg`, with no
axiom beyond Lean's.
-/
module

public import Perennial.Proof.context.Results

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section test
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- `WithCancel` of `Background()` or a `*valueCtx` chain over it: a `*cancelCtx` with no deadline,
done only by its cancel function, which needs nothing. -/
theorem wp_WithCancel_ctxBg_true (parent : GoInterfaceOk) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ ctxBg parent }}
      (App (Val (@! context.WithCancel)) (Val #(GoInterface.ok parent)))
    {{ (ctx' : GoInterfaceOk) (γ' : ContextNames) (cancel : GoFunc),
        RET (PairV #(interface.ok ctx') #cancel);
        cancelSpec cancel γ' iprop(True) ∗
        isContext ctx' { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } ∗
        isCancelCtxCtx ctx'
          { Values := ∅, Deadline := none, Done_gn := γ', PDone := iprop(True) } }} := by
  iintro %Φ ⟨#Hpkg, #Hbg⟩ HΦ
  iapply wp_WithCancel_ctxBg parent iprop(True) $$ [$Hpkg $Hbg]
  inext
  iintro %ctx' %γ' %cancel ⟨#Hcancel, #Hctx, #Hcc, -⟩
  iapply HΦ
  iframe #

/-- Two `WithValue`s over `Background()` give a `ctxBg` context. -/
theorem ctxBg_two_values (q1 q2 : Loc) (k1 k2 : GoInterfaceOk) (v1 v2 : GoInterface) :
    vctxField q1 ↦□ (interface.ok backgroundCtxVal : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q1 ↦□ (interface.ok k1 : GoInterface) ∗
      structFieldRef context.valueCtx go!"val" q1 ↦□ v1 ∗
      vctxField q2 ↦□
        (interface.ok (interface.mk (go.GoType.PointerType valueCtx.ty) #q1) : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q2 ↦□ (interface.ok k2 : GoInterface) ∗
      structFieldRef context.valueCtx go!"val" q2 ↦□ v2 ⊢
      ctxBg (GF := GF) (interface.mk (go.GoType.PointerType valueCtx.ty) #q2) := by
  iintro ⟨#Hf1, #Hk1, #Hv1, #Hf2, #Hk2, #Hv2⟩
  ihave #H0 := ctxBg_background (GF := GF)
  ihave #H1 := ctxBg_valueCtx q1 backgroundCtxVal k1 v1 $$ [$Hf1 $Hk1 $Hv1 $H0]
  iapply ctxBg_valueCtx q2 _ k2 v2 $$ [$Hf2 $Hk2 $Hv2 $H1]

end test

end context

end Perennial

/--
info: 'Perennial.context.wp_WithCancel_ctxBg_true' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Perennial.context.wp_WithCancel_ctxBg_true

/--
info: 'Perennial.context.ctxBg_two_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Perennial.context.ctxBg_two_values

/--
info: 'Perennial.context.wp_WithCancel_foreign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Perennial.context.wp_WithCancel_foreign
