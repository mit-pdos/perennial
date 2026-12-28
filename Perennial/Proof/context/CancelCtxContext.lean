/-
A `*cancelCtx` is a context: `isContext_cancelCtx_of` (from the specs of its methods), its
`childCancelSpec` (`childCancelSpec_cancelCtx_of`), its `Err()` and `cancel` for unknown or any
allowed errors (`wp_cancelCtx_Err_any_of`, `wp_cancelCtx_cancel_any_of`), and `parentCancelCtx(c)` for a `*cancelCtx`
`c` (`wp_parentCancelCtx_self_of`: a second triple of `parentCancelCtx`, with the exact result,
proved from its code, for `isContext`'s `"#HParentCC"`). The specs they use are hypotheses;
`Results.lean` has them under their old names, without them.
-/
module

public import Perennial.Proof.context.CancelCtxCells
public import Perennial.Proof.context.CtxValue
public import Perennial.Proof.context.ValueCtxContext
public import Perennial.Spec.context.cancelCtx__Done
public import Perennial.Spec.context.cancelCtx__Err
public import Perennial.Spec.context.cancelCtx__Value
public import Perennial.Spec.context.cancelCtx__cancel

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- `c.Done()` for a `*cancelCtx` whose errors are context errors (`isCancelCtxOf`). -/
theorem wp_cancelCtx_Done_any_of
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (c : Loc) (γ : ContextNames) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P }}
      (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"Done" #c)) (Val #()))
    {{ (ch : GoChan) (γch : ChanNames), RET #ch; isContextDone (cdesc γ P) ch γch ∗
        doneFresh γ P ch }} := by
  iintro %Φ ⟨#Hpkg, #Hc⟩ HΦ
  iunfold isCancelCtxOf at Hc
  icases Hc with ⟨%X, #Hc, -⟩
  iapply wp_cancelCtx_Done c γ P X $$ [$Hpkg $Hc] HΦ

/-- `parentCancelCtx(p)` for a `*cancelCtx` `p` whose Done channel `ch` (once determined, e.g.
by an earlier `p.Done()`) is not `closedchan`: it returns `p`. -/
theorem wp_parentCancelCtx_self_of
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Value : context.cancelCtx.Value.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (p : Loc) (γ : ContextNames) (P : IProp GF) (ch cch : GoChan)
    (hcch : ch ≠ cch) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf p γ P ∗
        dghostVar γ.doneGn .discard (some ch) ∗ globalAddr context.closedchan ↦□ cch }}
      (App (Val (@! context.parentCancelCtx))
        (Val #(interface.ok (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #p))))
    {{ RET (PairV #p #true); True }} := by
  have wp_done_Load_known := wp_done_Load_known_of wp_VLoad
  have wp_cancelCtx_Done := wp_cancelCtx_Done_any_of wp_cancelCtx_Done
  wp_start as ⟨#Hp, #Hd, #Hcch⟩
  wp_auto
  wp_apply wp_cancelCtx_Done p _ _ $$ [$Hp] as %ch' %γch' ⟨#Hd', -⟩
  ihave #Hdd' := isContextDone_doneGn _ _ _ $$ Hd'
  ihave %heq := dghostVar_agree _ _ _ _ _ $$ Hd Hdd'
  cases heq
  ihave #Hch := isContextDone_is_chan _ _ _ $$ Hd'
  ihave %hnn := isChan_ne_nil _ _ $$ Hch
  rw [decide_eq_false hcch]
  wp_auto
  rw [decide_eq_false hnn]
  wp_auto
  wp_apply wp_cancelCtx_Value p _ _ $$ [$Hp]
  wp_apply wp_done_Load_known p _ _ ch $$ [$Hp $Hd]
  iapply HΦ; itrivial

/-- `c.Err()` for a `*cancelCtx` whose allowed errors are not known (`isCancelCtxOf`):
`context.cancelCtx.Err.spec` without what it says of them. -/
theorem wp_cancelCtx_Err_any_of
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (c : Loc) (γ : ContextNames) (P : IProp GF) (cl : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P ∗
        (if cl then ContextClosed γ else iprop(True)) }}
      (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"Err" #c)) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜cl = true → e ≠ interface.nil⌝ ∗
        (if e = interface.nil then iprop(True)
         else iprop(⌜isTypedErr e⌝ ∗ isCtxErr e ∗ □ P ∗ ContextClosed γ)) }} := by
  iintro %Φ ⟨#Hpkg, #Hc, Hcl⟩ HΦ
  iunfold isCancelCtxOf at Hc
  icases Hc with ⟨%X, #Hc, #Hs⟩
  iapply wp_cancelCtx_Err c γ P X cl $$ [$Hpkg $Hc $Hcl]
  inext
  iintro %e ⟨%hcl, He⟩
  iapply HΦ
  isplitl []
  · ipureintro; exact hcl
  iapply errPost_std $$ Hs He

/-- `c.Err()` for a `*cancelCtx` with the context errors `A` allows (`isCancelCtxOfA`). -/
theorem wp_cancelCtx_ErrA_of
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (c : Loc) (γ : ContextNames) (P : IProp GF) (A : GoInterface → Prop) (cl : Bool) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P A ∗
        (if cl then ContextClosed γ else iprop(True)) }}
      (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"Err" #c)) (Val #()))
    {{ (e : GoInterface), RET #e; ⌜cl = true → e ≠ interface.nil⌝ ∗
        (if e = interface.nil then iprop(True)
         else iprop(⌜isTypedErr e⌝ ∗ isCtxErr e ∗ □ P ∗ ContextClosed γ ∗ ⌜A e⌝)) }} := by
  iintro %Φ ⟨#Hpkg, #Hc, Hcl⟩ HΦ
  iapply wp_cancelCtx_Err c γ P (CtxErrs.std A) cl $$ [$Hpkg $Hc $Hcl]
  inext
  iintro %e ⟨%hcl, He⟩
  iapply HΦ
  isplitl []
  · ipureintro; exact hcl
  by_cases he : e = interface.nil
  · simp only [he, ↓reduceIte]; itrivial
  · simp only [he, ↓reduceIte, CtxErrs.std_err]
    icases He with ⟨%ht, ⟨#Hce, %hA⟩, #Hp, #Hcl'⟩
    isplitl []; · ipureintro; exact ht
    isplitl []; · iexact Hce
    isplitl []; · imodintro; iexact Hp
    isplitl []; · iexact Hcl'
    ipureintro; exact hA

/-- `c.cancel(rm, err, cause)` for a `*cancelCtx` with the context errors `A` allows
(`isCancelCtxOfA`), any cause. -/
theorem wp_cancelCtx_cancelA_of
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (c : Loc) (γ : ContextNames) (P : IProp GF) (A : GoInterface → Prop) (rm : Bool)
    (err cause : GoInterface) (herr : isTypedErr err) (hA : A err) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P A ∗ isCtxErr err ∗ □ P ∗
        (if rm then iprop(∃ parent : GoInterfaceOk,
            structFieldRef context.cancelCtx go!"Context" c ↦□ (interface.ok parent : GoInterface) ∗
            isParentCtx parent)
         else iprop(True)) }}
      (App (App (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"cancel" #c))
        (Val #rm)) (Val #err)) (Val #cause))
    {{ RET #(); ContextClosed γ }} := by
  iintro %Φ ⟨#Hpkg, #Hc, #Hce, #Hp, Hrm⟩ HΦ
  iapply wp_cancelCtx_cancel c γ P (CtxErrs.std A) rm err cause herr $$ [Hrm] HΦ
  simp only [CtxErrs.std_err, CtxErrs.std_cause]
  iframe Hrm
  iframe #
  ipureintro; exact hA

/-- `c.cancel(rm, err, cause)` for a `*cancelCtx` that any context error may cancel
(`isCancelCtxOfA c γ P (fun _ => True)`): `context.cancelCtx.cancel.spec` with nothing to show of
`err` but that it is a typed context error. -/
theorem wp_cancelCtx_cancel_any_of
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (c : Loc) (γ : ContextNames) (P : IProp GF) (rm : Bool) (err cause : GoInterface)
    (herr : isTypedErr err) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P (fun _ => True) ∗
        isCtxErr err ∗ □ P ∗
        (if rm then iprop(∃ parent : GoInterfaceOk,
            structFieldRef context.cancelCtx go!"Context" c ↦□ (interface.ok parent : GoInterface) ∗
            isParentCtx parent)
         else iprop(True)) }}
      (App (App (App (Val #(methods (go.GoType.PointerType context.cancelCtx.ty) go!"cancel" #c))
        (Val #rm)) (Val #err)) (Val #cause))
    {{ RET #(); ContextClosed γ }} :=
  wp_cancelCtx_cancelA_of wp_cancelCtx_cancel c γ P (fun _ => True) rm err cause herr trivial

/-- The `childCancelSpec` of a `*cancelCtx` child whose Done proposition follows from the
parent's. -/
theorem childCancelSpec_cancelCtx_of
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (c : Loc) (γ : ContextNames) (P Q : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfA c γ P (fun _ => True) ∗
        □ (Q -∗ P) ⊢
      childCancelSpec Q (interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) := by
  have wp_cancelCtx_cancel := wp_cancelCtx_cancel_any_of wp_cancelCtx_cancel
  iintro ⟨#Hpkg, #Hc, #HQ⟩
  simp only [childCancelSpec]
  isplitl []
  · ipureintro; first | trivial | simp
  imodintro
  iintro %err %cause %Φ %herr #Hce #Hq HΦ
  iapply wp_cancelCtx_cancel c γ P false err cause herr $$ [$Hpkg $Hc $Hce]
  · isplitl []
    · imodintro; iapply HQ $$ Hq
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  inext; iintro -; iexact HΦ

/-- `childCancelSpec_cancelCtx_of` for a `*cancelCtx` child with any errors `Y`, which has the
parent's. -/
theorem childCancelSpecX_cancelCtx_of
    (wp_cancelCtx_cancel : context.cancelCtx.cancel.spec (GF := GF) (hG := hG))
    (X Y : CtxErrs GF) (c : Loc) (γ : ContextNames) (P Q : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfX c γ P Y ∗ CtxErrs.sub X Y ∗
        □ (Q -∗ P) ⊢
      childCancelSpecX X Q (interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) := by
  iintro ⟨#Hpkg, #Hc, #Hs, #HQ⟩
  simp only [childCancelSpecX]
  isplitl []
  · ipureintro; first | trivial | simp
  imodintro
  iintro %err %cause %Φ %herr #He #Hca #Hq HΦ
  ihave #He' := CtxErrs.sub_err _ _ _ $$ Hs He
  ihave #Hca' := CtxErrs.sub_cause _ _ _ $$ Hs Hca
  iapply wp_cancelCtx_cancel c γ P Y false err cause herr $$ [$Hpkg $Hc $He' $Hca']
  · isplitl []
    · imodintro; iapply HQ $$ Hq
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  inext; iintro -; iexact HΦ

/-- A `*cancelCtx`'s `Done()` returns the Done channel of a context. -/
theorem childDoneSpec_cancelCtx_of
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (c : Loc) (γ : ContextNames) (P : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfX c γ P X ⊢
      childDoneSpec (interface.mkOk (go.GoType.PointerType context.cancelCtx.ty) #c) := by
  iintro ⟨#Hpkg, #Hc⟩
  simp only [childDoneSpec]
  iexists cdesc γ P
  unfold doneSpec
  imodintro
  iintro %Φ - HΦ
  iapply wp_cancelCtx_Done $$ [$Hpkg $Hc]
  inext
  iintro %ch %γch ⟨#Hd, -⟩
  iapply HΦ $$ Hd

/-- **A `*cancelCtx` `c` with the errors `X`** (names `γ`, Done proposition `P`) whose parent has the
deadline `s.Deadline` is a context described by `s` with these errors. -/
theorem isContextX_cancelCtx_of
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (c : Loc) (γ : ContextNames) (P : IProp GF) (parent : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) (hγ : s.Done_gn = γ) (hP : s.PDone = P) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOfX c γ P X ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗ deadlineSpec parent s.Deadline ⊢
      isContextX X (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c) s := by
  iintro ⟨#Hpkg, #Hc, #Hf, #Hdl⟩
  subst hγ hP
  unfold isContextX isParentX
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    iapply wp_cancelCtx_Err c _ _ X false $$ [$Hpkg $Hc]
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    inext
    iintro %e ⟨-, He⟩
    iapply HΦ $$ He
  isplitl []
  · unfold deadlineSpec
    imodintro
    iintro %Φ - HΦ
    rw [method_unfold (t := go.GoType.PointerType context.cancelCtx.ty) (m := go!"Deadline")]
    wp_auto
    iapply Hdl
    · itrivial
    inext; iexact HΦ
  isplitl []
  · unfold doneSpec
    imodintro
    iintro %Φ - HΦ
    iapply wp_cancelCtx_Done $$ [$Hpkg $Hc]
    inext
    iintro %ch %γch ⟨#Hd, -⟩
    iapply HΦ
    iapply isContextDone_congr $$ Hd
    · unfold cdesc; simp
    · unfold cdesc; simp
  isplitl []
  · imodintro
    iintro %Φ #Hcl HT HΦ
    iapply wp_cancelCtx_Err c _ _ X true $$ [$Hpkg $Hc]
    · simp only [↓reduceIte]; iexact Hcl
    inext
    iintro %e ⟨%hne, He⟩
    have hne := hne rfl
    rw [ite_eq_right hne]
    icases He with ⟨%ht, #Hce, -, -⟩
    iapply HΦ $$ %e %ht Hce HT
  isplitl []
  · ipureintro; exact ptrCancelCtx_ne_stopCtx
  unfold innerCancelCtxX
  iexists c, s.PDone, X
  isplitl []; · iapply ctxValue_cancel_key
  isplitl []; · iexact Hc
  isplitl []; · iapply CtxErrs.sub_refl
  imodintro; iintro #Hp; iexact Hp

/-- A `*cancelCtx` `c` (names `γ`, Done proposition `P`) whose parent has the deadline
`s.Deadline` is a context described by `s`. -/
theorem isContext_cancelCtx_of
    (wp_cancelCtx_Done : context.cancelCtx.Done.spec (GF := GF) (hG := hG))
    (wp_cancelCtx_Err : context.cancelCtx.Err.spec (GF := GF) (hG := hG))
    (_wp_cancelCtx_Value : context.cancelCtx.Value.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (c : Loc) (γ : ContextNames) (P : IProp GF) (parent : GoInterfaceOk)
    (s : ContextDesc (IProp GF)) (hγ : s.Done_gn = γ) (hP : s.PDone = P) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isCancelCtxOf c γ P ∗
        ctxField c ↦□ (interface.ok parent : GoInterface) ∗ deadlineSpec parent s.Deadline ⊢
      isContext (interface.mk (go.GoType.PointerType context.cancelCtx.ty) #c) s := by
  iintro ⟨#Hpkg, #Hc, #Hf, #Hdl⟩
  iunfold isCancelCtxOf at Hc
  icases Hc with ⟨%X, #Hc, #Hs⟩
  ihave #HX := isContextX_cancelCtx_of wp_cancelCtx_Done wp_cancelCtx_Err X c γ P parent s hγ hP $$
    [$Hpkg $Hc $Hf $Hdl]
  iapply isContext_isContextX_of wp_VLoad
  isplitl []; · iexact Hpkg
  ihave #Hid : □ (s.PDone -∗ s.PDone) $$ []
  · imodintro; iintro H; iexact H
  iapply isContextX_mono X _ _ s s.PDone $$ Hs Hid HX

end wps

end context

end Perennial
