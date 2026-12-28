/-
A `*valueCtx` (the context `WithValue` returns) over any context is a context:
`isContext_valueCtx_of`.

Why `isContext`'s WP clauses alone would not suffice, and it has `"#HInner"`: the new context's `Value(&cancelCtxKey)` is
`value(parent, &cancelCtxKey)`, and `parentCancelCtx(child)` calls it. `value` does not call
`parent.Value`: it inspects the parent's dynamic type and, for a `*cancelCtx` or a `*timerCtx`,
returns the `*cancelCtx` it finds itself (and walks a `*valueCtx`'s fields). `isContext` specifies
only the parent's methods (`"#HValue"` its `Value(&cancelCtxKey)`, `"#HParentCC"` the whole call
`parentCancelCtx(parent)`), so neither gives what `value(parent, &cancelCtxKey)` returns, nor that
the `*cancelCtx` it returns has the context's Done channel. `innerCancelCtx x s` (`Base.lean`;
`isContext`'s `"#HInner"`) says both:
`value(x, &cancelCtxKey)` and `x.Value(&cancelCtxKey)` return a `*cancelCtx` `pc` (`ctxValue`, at
the key `&cancelCtxKey`) that has `s`'s ghost names, and whose Done proposition gives `s`'s. It
holds of every `*cancelCtx` made by `WithCancel` (`innerCancelCtx_cancelCtx`, from
`isCancelCtxCtx`), of a `*timerCtx` (`innerCancelCtx_timer`) and is kept by `WithValue`
(`innerCancelCtx_valueCtx`).

A `*valueCtx` `q` with parent `p` (`Context` field read-only): `Deadline`, `Done` and `Err` are
promoted from the embedded `Context`, so they are `p`'s (`wp_valueCtx_Deadline` etc.), and its
innermost `*cancelCtx` is `p`'s (`innerCancelCtxX_valueCtx`): `isParentX_valueCtx` and
`isContextX_valueCtx`, for any errors. `isContext`'s other clauses follow from the innermost
`*cancelCtx` (`isContext_isContextX_of`; `wp_parentCancelCtx_innerX_of` for `parentCancelCtx`). The
key must not be `&cancelCtxKey` itself, and comparing it with `&cancelCtxKey` must not panic
(`keyEqOk`); `notIntPtrKey key` gives both (`isContext_valueCtx_notIntPtr_of`).
-/
module

public import Perennial.Proof.context.CtxValue
public import Perennial.Proof.context.CancelCtxCells

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace context

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

open ContextDesc

/-- **A `*cancelCtx` made by `WithCancel` (`isCancelCtxCtx`) is its own innermost `*cancelCtx`.** -/
theorem innerCancelCtx_cancelCtx (ctx : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isCancelCtxCtx ctx s ⊢ innerCancelCtx ctx s := by
  iintro #Hcc
  unfold isCancelCtxCtx
  icases Hcc with ⟨%p, %hp, #Hp⟩
  subst hp
  unfold innerCancelCtx
  iexists p, s.PDone
  isplitl []
  · iapply ctxValue_cancel_key
  iframe #
  imodintro; iintro #H; iexact H

/-- **A `*timerCtx` `c`'s innermost `*cancelCtx` is its embedded one, `tcc c`.** -/
theorem innerCancelCtx_timer (c : Loc) (s : ContextDesc (IProp GF)) (Pp : IProp GF) :
    isCancelCtxOf (tcc c) s.Done_gn Pp ∗ □ (□ Pp -∗ s.PDone) ⊢
      innerCancelCtx (interface.mk (go.GoType.PointerType timerCtx.ty) #c) s := by
  iintro ⟨#Hc, #Hw⟩
  unfold innerCancelCtx
  iexists (tcc c), Pp
  iframe #
  iapply ctxValue_timer_key

/-- **A `*valueCtx` whose key is not `&cancelCtxKey` has its parent's innermost `*cancelCtx`.** -/
theorem innerCancelCtx_valueCtx (q : Loc) (p : GoInterfaceOk) (key v : GoInterface)
    (s : ContextDesc (IProp GF)) (hk : key ≠ cancelCtxKeyAny) :
    vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗
      keyEqOk (GF := GF) cancelCtxKeyAny key ∗ innerCancelCtx p s ⊢
      innerCancelCtx (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s := by
  iintro ⟨#Hf, #Hk, #Hv, #Heq, #Hi⟩
  unfold innerCancelCtx
  icases Hi with ⟨%pc, %Pp, #Hpv, #Hc, #Hw⟩
  iexists pc, Pp
  iframe #
  iapply ctxValue_valueCtx q p key v
  have hk' : ¬ (cancelCtxKeyAny = key) := fun h => hk h.symm
  simp only [hk', ↓reduceIte]
  iframe #

/-- `notIntPtrKey key` gives `innerCancelCtx_valueCtx`'s premises on the key. -/
theorem keyEqOk_cancelCtxKey_of_notIntPtr (key : GoInterface) (hk : notIntPtrKey key) :
    key ≠ cancelCtxKeyAny ∧ (⊢ keyEqOk (GF := GF) cancelCtxKeyAny key) := by
  constructor
  · intro h
    exact hk _ h rfl
  · apply keyEqOk_of_ty_ne
    intro ki kk h1 h2 h3
    cases h1
    exact hk kk h2 h3.symm

/-- `Deadline()` of a `*valueCtx` is its parent's (promoted from the embedded `Context`). -/
theorem wp_valueCtx_Deadline (q : Loc) (p : GoInterfaceOk) (Φ : val → IProp GF) :
    vctxField q ↦□ (interface.ok p : GoInterface) ⊢
      WP (App (Val #(methods p.ty go!"Deadline" p.v)) (Val #())) {{ Φ }} -∗
      WP (App (Val #(methods (go.GoType.PointerType valueCtx.ty) go!"Deadline" #q)) (Val #()))
        {{ Φ }} := by
  iintro #Hf Hwp
  rw [method_unfold (t := go.GoType.PointerType valueCtx.ty) (m := go!"Deadline")]
  wp_auto
  iexact Hwp

/-- `Done()` of a `*valueCtx` is its parent's. -/
theorem wp_valueCtx_Done (q : Loc) (p : GoInterfaceOk) (Φ : val → IProp GF) :
    vctxField q ↦□ (interface.ok p : GoInterface) ⊢
      WP (App (Val #(methods p.ty go!"Done" p.v)) (Val #())) {{ Φ }} -∗
      WP (App (Val #(methods (go.GoType.PointerType valueCtx.ty) go!"Done" #q)) (Val #()))
        {{ Φ }} := by
  iintro #Hf Hwp
  rw [method_unfold (t := go.GoType.PointerType valueCtx.ty) (m := go!"Done")]
  wp_auto
  iexact Hwp

/-- `Err()` of a `*valueCtx` is its parent's. -/
theorem wp_valueCtx_Err (q : Loc) (p : GoInterfaceOk) (Φ : val → IProp GF) :
    vctxField q ↦□ (interface.ok p : GoInterface) ⊢
      WP (App (Val #(methods p.ty go!"Err" p.v)) (Val #())) {{ Φ }} -∗
      WP (App (Val #(methods (go.GoType.PointerType valueCtx.ty) go!"Err" #q)) (Val #()))
        {{ Φ }} := by
  iintro #Hf Hwp
  rw [method_unfold (t := go.GoType.PointerType valueCtx.ty) (m := go!"Err")]
  wp_auto
  iexact Hwp

theorem ptrValueCtx_ne_stopCtx :
    go.GoType.PointerType context.valueCtx.ty ≠ context.stopCtx.ty := by
  unfold context.stopCtx.ty
  intro h; cases h

/-- **`parentCancelCtx(x)` for a context `x` whose innermost `*cancelCtx` is known**, with any errors
`X`, once `x`'s Done channel `ch` is determined and is not `closedchan`: it returns that
`*cancelCtx`, `pc`. Only `x`'s `Done()` is used of `x` (its result is `ch`, by the ghost names). -/
theorem wp_parentCancelCtx_innerX_of
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (X : CtxErrs GF) (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) (ch cch : GoChan)
    (hcch : ch ≠ cch) (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ doneSpec x s ∗ innerCancelCtxX X x s ∗
      dghostVar s.Done_gn.doneGn .discard (some ch) ∗ globalAddr context.closedchan ↦□ cch ⊢
      ▷ (∀ (p : Loc) (Pp : IProp GF) (Xp : CtxErrs GF),
          isCancelCtxOfX p s.Done_gn Pp Xp -∗ CtxErrs.sub Xp X -∗ □ (□ Pp -∗ s.PDone) -∗
            Φ (PairV #p #true)) -∗
      WP (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok x))) {{ Φ }} := by
  have wp_done_Load_known := wp_done_Load_knownX_of wp_VLoad
  iintro ⟨#Hpkg, #HDone, #Hi, #Hd, #Hcch⟩ HΦ
  iunfold doneSpec at HDone
  iunfold innerCancelCtxX at Hi
  icases Hi with ⟨%pc, %Pp, %Xp, #Hpv, #Hc, #Hs, #Hw⟩
  wp_func_call
  wp_call
  wp_auto
  wp_apply HDone as %ch' %γch' #Hd'
  ihave #Hdd' := isContextDone_doneGn _ _ _ $$ Hd'
  ihave %heq := dghostVar_agree _ _ _ _ _ $$ Hd Hdd'
  cases heq
  ihave #Hch := isContextDone_is_chan _ _ _ $$ Hd'
  ihave %hnn := isChan_ne_nil _ _ $$ Hch
  rw [decide_eq_false hcch]
  wp_auto
  rw [decide_eq_false hnn]
  wp_auto
  unfold cancelCtxKeyAny
  wp_apply ctxValue_Value x _ _ $$ [$Hpkg $Hpv] as %w %hw
  subst hw
  wp_auto
  wp_apply wp_done_Load_known pc _ _ _ ch $$ [$Hpkg $Hc $Hd]
  iapply HΦ $$ Hc Hs Hw

/-- `wp_parentCancelCtx_innerX_of` for a context whose innermost `*cancelCtx` has context errors
(`innerCancelCtx`). -/
theorem wp_parentCancelCtx_inner_of
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (x : GoInterfaceOk) (s : ContextDesc (IProp GF)) (ch cch : GoChan) (hcch : ch ≠ cch)
    (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      □ (∀ Φ : val → IProp GF, True -∗
        ▷ (∀ (ch : GoChan) (γch : ChanNames), isContextDone s ch γch -∗ Φ #ch) -∗
        WP (App (Val #(methods x.ty go!"Done" x.v)) (Val #())) {{ Φ }}) ∗
      innerCancelCtx x s ∗
      dghostVar s.Done_gn.doneGn .discard (some ch) ∗ globalAddr context.closedchan ↦□ cch ⊢
      ▷ (∀ (p : Loc) (γp : ContextNames) (Pp : IProp GF),
          isCancelCtxOf p γp Pp -∗ □ (□ Pp -∗ s.PDone) -∗ Φ (PairV #p #true)) -∗
      WP (App (Val (@! context.parentCancelCtx)) (Val #(interface.ok x))) {{ Φ }} := by
  iintro ⟨#Hpkg, #HDone, #Hi, #Hd, #Hcch⟩ HΦ
  ihave #Hi' := innerCancelCtx_X _ _ $$ Hi
  iapply wp_parentCancelCtx_innerX_of wp_VLoad _ x s ch cch hcch Φ $$ []
  · isplitl []; · iexact Hpkg
    isplitl []; · unfold doneSpec; iexact HDone
    iframe #
  inext
  iintro %p %Pp %Xp #Hc #Hs #Hw
  iapply HΦ $$ [] Hw
  iapply isCancelCtxOfX_of $$ Hs Hc

/-- **`isContextX` at the context errors is `isContext`** (with `isContextX_isContext`): what
`isContext` adds, `Value(&cancelCtxKey)` and `parentCancelCtx(c)`, follows from the innermost
`*cancelCtx`. -/
theorem isContext_isContextX_of
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (c : GoInterfaceOk) (s : ContextDesc (IProp GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗
      isContextX (CtxErrs.std (fun _ => True)) c s ⊢ isContext c s := by
  iintro ⟨#Hpkg, #Hctx⟩
  iunfold isContextX at Hctx
  icases Hctx with ⟨#HErr, #HPar⟩
  iunfold isParentX at HPar
  icases HPar with ⟨#HDeadline, #HDone, #HErrDone, %Hstop, #HInner⟩
  ihave #HI := innerCancelCtxX_of _ _ _ $$ [] HInner
  · iapply CtxErrs.sub_refl
  unfold isContext isContextDef
  isplitl []; · unfold deadlineSpec; iexact HDeadline
  isplitl []; · unfold doneSpec; iexact HDone
  isplitl []
  · iintro %cl
    imodintro
    iintro %Φ Hpre HΦ
    cases cl
    case Done =>
      iapply HErrDone $$ Hpre []
      · itrivial
      inext
      iintro %e %ht #He -
      have hne : e ≠ interface.nil := by
        intro h; subst h; exact ht
      simp only [CtxErrs.std_err]
      icases He with ⟨#Hce, -⟩
      iapply HΦ
      · ipureintro; exact hne
      · rw [ite_eq_right hne]; iexact Hce
    all_goals
      iapply HErr
      · itrivial
      inext
      iintro %e He
      by_cases he : e = interface.nil
      · subst he
        iapply HΦ
        · dsimp only; simp only [ite_true]; itrivial
        · simp only [ite_true]; itrivial
      · rw [ite_eq_right he] at *
        simp only [CtxErrs.std_err]
        icases He with ⟨-, ⟨#Hce, -⟩, #Hp, #Hcl⟩
        iapply HΦ
        · rw [ite_eq_right he]; iframe #
        · rw [ite_eq_right he]; iexact Hce
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    iunfold innerCancelCtx at HI
    icases HI with ⟨%pc, %Pp, #Hpv, #Hc, -⟩
    iapply ctxValue_Value _ _ _ $$ [$Hpkg $Hpv]
    inext
    iintro %w %hw
    subst hw
    iapply HΦ
    simp only [isCancelCtxAny, ↓reduceIte]
    iexists pc
    isplitl []
    · ipureintro; rfl
    · unfold isCancelCtx; iexists s.Done_gn, Pp; iexact Hc
  isplitl []
  · imodintro
    iintro %Φ #Hcl HΦ
    imod innerCancelCtxX_PDone $$ HInner Hcl with #Hp
    iapply HErrDone $$ Hcl []
    · itrivial
    inext
    iintro %e %ht #He -
    simp only [CtxErrs.std_err]
    icases He with ⟨#Hce, -⟩
    iapply HΦ $$ %e %ht Hce
    imodintro; iexact Hp
  isplitl []
  · imodintro
    iintro %ch #Hd
    iunfold innerCancelCtxX at HInner
    icases HInner with ⟨%pc, %Pp, %Xp, -, #Hc, -, -⟩
    iapply cancelCtx_doneFresh $$ Hc Hd
  isplitl []
  · isplitl []
    · ipureintro; exact Hstop
    · imodintro
      iintro %ch %cch %Φ #Hd #Hcch %hne HΦ
      iapply wp_parentCancelCtx_inner_of wp_VLoad c s ch cch hne $$ [] HΦ
      isplitl []; · iexact Hpkg
      isplitl []; · unfold doneSpec; iexact HDone
      iframe #
  isplitl []
  · iapply isClosedchanInit_of_init $$ Hpkg
  iexact HI

/-- `innerCancelCtx_valueCtx` for any errors. -/
theorem innerCancelCtxX_valueCtx (X : CtxErrs GF) (q : Loc) (p : GoInterfaceOk)
    (key v : GoInterface) (s : ContextDesc (IProp GF)) (hk : key ≠ cancelCtxKeyAny) :
    vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗
      keyEqOk (GF := GF) cancelCtxKeyAny key ∗ innerCancelCtxX X p s ⊢
      innerCancelCtxX X (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s := by
  iintro ⟨#Hf, #Hk, #Hv, #Heq, #Hi⟩
  unfold innerCancelCtxX
  icases Hi with ⟨%pc, %Pp, %Xp, #Hpv, #Hc, #Hs, #Hw⟩
  iexists pc, Pp, Xp
  iframe #
  iapply ctxValue_valueCtx q p key v
  have hk' : ¬ (cancelCtxKeyAny = key) := fun h => hk h.symm
  simp only [hk', ↓reduceIte]
  iframe #

/-- **A `*valueCtx` over a parent is a parent** with the same description and errors (any errors, and
whatever `Err()` borrows). `q`'s fields as `WithValue`'s post gives them; the key is not
`&cancelCtxKey`, and comparing it with `&cancelCtxKey` does not panic (`keyEqOk`). -/
theorem isParentX_valueCtx (X : CtxErrs GF) (T : IProp GF) (q : Loc) (p : GoInterfaceOk)
    (key v : GoInterface) (s : ContextDesc (IProp GF)) (hk : key ≠ cancelCtxKeyAny) :
    isParentX X T p s ∗ vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗
      keyEqOk (GF := GF) cancelCtxKeyAny key ⊢
      isParentX X T (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s := by
  iintro ⟨#Hctx, #Hf, #Hk, #Hv, #Heq⟩
  unfold isParentX
  icases Hctx with ⟨#HDeadline, #HDone, #HErrDone, -, #Hi⟩
  isplitl []
  · unfold deadlineSpec
    imodintro
    iintro %Φ - HΦ
    iapply wp_valueCtx_Deadline q p $$ Hf
    iapply HDeadline $$ [] HΦ
    itrivial
  isplitl []
  · unfold doneSpec
    imodintro
    iintro %Φ - HΦ
    iapply wp_valueCtx_Done q p $$ Hf
    iapply HDone $$ [] HΦ
    itrivial
  isplitl []
  · imodintro
    iintro %Φ #Hcl HT HΦ
    iapply wp_valueCtx_Err q p $$ Hf
    iapply HErrDone $$ Hcl HT HΦ
  isplitl []
  · ipureintro; exact ptrValueCtx_ne_stopCtx
  iapply innerCancelCtxX_valueCtx X q p key v s hk
  iframe #

/-- `isParentX_valueCtx` for a context (`isContextX`). -/
theorem isContextX_valueCtx (X : CtxErrs GF) (q : Loc) (p : GoInterfaceOk)
    (key v : GoInterface) (s : ContextDesc (IProp GF)) (hk : key ≠ cancelCtxKeyAny) :
    isContextX X p s ∗ vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗
      keyEqOk (GF := GF) cancelCtxKeyAny key ⊢
      isContextX X (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s := by
  iintro ⟨#Hctx, #Hf, #Hk, #Hv, #Heq⟩
  unfold isContextX
  icases Hctx with ⟨#HErr, #HPar⟩
  isplitl []
  · imodintro
    iintro %Φ - HΦ
    iapply wp_valueCtx_Err q p $$ Hf
    iapply HErr $$ [] HΦ
    itrivial
  iapply isParentX_valueCtx X iprop(True) q p key v s hk
  iframe #

/-- **A `*valueCtx` over a context is a context** with the parent's descriptor (and the same
innermost `*cancelCtx`, `"#HInner"`): `isContextX_valueCtx` at the context errors
(`isContext_valueCtx_notIntPtr_of` for a key that is no `*int`). -/
theorem isContext_valueCtx_of
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (q : Loc) (p : GoInterfaceOk) (key v : GoInterface) (s : ContextDesc (IProp GF))
    (hk : key ≠ cancelCtxKeyAny) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext p s ∗
      vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ∗
      keyEqOk (GF := GF) cancelCtxKeyAny key ⊢
      isContext (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s := by
  iintro ⟨#Hpkg, #Hctx, #Hf, #Hk, #Hv, #Heq⟩
  ihave #HX := isContextX_isContext _ _ $$ Hctx
  iapply isContext_isContextX_of wp_VLoad
  isplitl []; · iexact Hpkg
  iapply isContextX_valueCtx _ q p key v s hk
  iframe #

/-- `isContext_valueCtx_of` for a key that is no `*int` (`notIntPtrKey`). -/
theorem isContext_valueCtx_notIntPtr_of
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (q : Loc) (p : GoInterfaceOk) (key v : GoInterface) (s : ContextDesc (IProp GF))
    (hk : notIntPtrKey key) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ isContext p s ∗
      vctxField q ↦□ (interface.ok p : GoInterface) ∗
      structFieldRef context.valueCtx go!"key" q ↦□ key ∗
      structFieldRef context.valueCtx go!"val" q ↦□ v ⊢
      isContext (interface.mk (go.GoType.PointerType valueCtx.ty) #q) s := by
  obtain ⟨hne, heq⟩ := keyEqOk_cancelCtxKey_of_notIntPtr (GF := GF) key hk
  iintro ⟨#Hpkg, #Hctx, #Hf, #Hk, #Hv⟩
  ihave #Heq : keyEqOk (GF := GF) cancelCtxKeyAny key $$ []
  · iapply heq
  iapply isContext_valueCtx_of wp_VLoad q p key v s hne
  iframe #

end proofs

end context

end Perennial
