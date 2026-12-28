/-
The proof of `context.cancelCtx.propagateCancel` (`(*cancelCtx).propagateCancel`).
-/
module

public import Perennial.Spec.context.cancelCtx__propagateCancel
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Spec.sync.atomic.Value__Load
public import Perennial.Spec.sync.atomic.Int32__Add
public import Perennial.Proof.context.CancelCtxCells
public import Perennial.Proof.context.CauseX
public import Perennial.Proof.context.ForeignParent
public import Perennial.Proof.context.ValueCtxContext
public import Perennial.Proof.context.BackgroundCtx

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : context.Assumptions]

/-- A parent that is never done, and any other parent (the local `have`s). The proof of the latter is one
for a parent whose innermost `*cancelCtx` is known (`fgn = false`) and one of unknown type
(`fgn = true`): they differ in what `parentCancelCtx` may return, and only the second reaches the
goroutine. -/
theorem context.cancelCtx.propagateCancel.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_VLoad : sync.atomic.Value.Load.spec (GF := GF) (hG := hG))
    (wp_Add : sync.atomic.Int32.Add.spec (GF := GF) (hG := hG)) :
    context.cancelCtx.propagateCancel.spec (GF := GF) (hG := hG) :=
  fun c parent k T [SafeMapKey (GF := GF) context.canceler.ty k] => by
  have wp_err_Load_frag := wp_err_Load_fragX_of wp_VLoad
  have wp_Cause_closed := wp_Cause_closed_of wp_Lock wp_Unlock
  have wp_propagateCancel_nilDone : ∀ (c : Loc) (parent : GoInterfaceOk) (k : GoInterface),
      {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
          ctxField c ↦ (interface.nil : GoInterface) ∗ nilDoneCtx parent }}
        (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
          (Val #(interface.ok parent)))
          (Val #k))
      {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) }} :=
    fun c parent k => by
      wp_start as ⟨Hf, #Hnd⟩
      unfold nilDoneCtx
      icases Hnd with ⟨-, #HDone⟩
      wp_auto
      wp_apply HDone
      iapply HΦ $$ Hf

  have wp_propagateCancel_X : ∀ (c : Loc) (fgn : Bool) (X : CtxErrs GF) (T : IProp GF)
          (parent : GoInterfaceOk) (s : ContextDesc (IProp GF)) (k : GoInterface)
          [SafeMapKey (GF := GF) context.canceler.ty k],
      {{ isPkgInit (PROP := IProp GF) pkg_id.context ∗
          ctxField c ↦ (interface.nil : GoInterface) ∗ T ∗ context.propagateParent fgn X T parent s k ∗
          childCancelSpecX X s.PDone k }}
        (App (App (Val (c @!! go.GoType.PointerType context.cancelCtx.ty @!! go!"propagateCancel"))
          (Val #(interface.ok parent)))
          (Val #k))
      {{ RET #(); ctxField c ↦ (interface.ok parent : GoInterface) ∗ T }} :=
    fun c fgn X T parent s k [SafeMapKey (GF := GF) context.canceler.ty k] => by
      wp_start as ⟨Hf, HT, #Hpp, #Hk⟩
      ihave #Hpkg : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
      · iPkgInit
      ihave #Hcci := isClosedchanInit_of_init $$ Hpkg
      ihave #Hi := Hcci
      iunfold isClosedchanInit at Hi
      icases Hi with ⟨%cch, %γc, #Hcch, #Hcchan, #Hcinv⟩
      cases k with
      | nil => simp only [childCancelSpecX]; iexfalso; iexact Hk
      | ok ki =>
      wp_auto
      iunfold context.propagateParent at Hpp
      icases Hpp with ⟨#HDone, #HErrDone, #HCause, #Hfresh, #Hpcc, #Hfgn⟩
      ihave #HDone2 := HDone
      iunfold doneSpec at HDone2
      wp_apply HDone2 as %ch %γch #Hd
      ihave #Hch := isContextDone_is_chan _ _ _ $$ Hd
      ihave %hnn := isChan_ne_nil _ _ $$ Hch
      rw [decide_eq_false hnn]
      wp_auto
      ihave #Hdg := isContextDone_doneGn _ _ _ $$ Hd
      simp only [childCancelSpecX]
      ihave #Hkc := Hk
      icases Hkc with ⟨-, #Hkc⟩
      by_cases hcc : ¬ (fgn = true ∨ ch ≠ cch)
      · have hf : fgn = false := by cases fgn <;> simp_all
        have hcc : ch = cch := Classical.byContradiction fun h => hcc (Or.inr h)
        subst hcc
        imod Hfresh $$ %ch %ch %γch %hf Hd Hcch with (%hne | ⟨#Hpd, #Hcl⟩)
        · exact absurd rfl hne
        wp_apply_core chan.wp_select_nonblocking_alt [iprop(False)]
            iprop(c_ptr ↦ c ∗ child_ptr ↦ (GoInterface.ok ki) ∗
              parent_ptr ↦ (interface.ok parent : GoInterface) ∗
              ctxField c ↦ (interface.ok parent : GoInterface) ∗ T)
            $$ [HΦ] [c child parent Hf HT] []
        · iapply BigSepL2.bigSepL2_singleton.2
          iintro ⟨c, child, parent, Hf, HT⟩
          simp only [chan.nonblockingAltClausePre]
          iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γc
          isplitr
          · ipureintro; rfl
          isplitr
          · iexact Hcchan
          iapply closed_chan_nonblocking_receive $$ Hcinv
          wp_auto
          wp_apply HErrDone $$ Hcl HT as %e %htyped #Hce HT
          wp_apply HCause $$ Hcl HT as %cause %hcne #Hca HT
          ihave #Hca : X.cause (causeOf e cause) $$ []
          · cases cause with
            | nil => exact absurd rfl hcne
            | ok ic => simp only [causeOf]; iexact Hca
          wp_apply Hkc
          · ipureintro; exact htyped
          · iexact Hce
          · iexact Hca
          · iexact Hpd
          iapply HΦ; iframe
        · iframe
        · iintro - Hnr
          icases BigSepL.bigSepL_singleton.1 $$ Hnr with Hfalse
          iexfalso; iexact Hfalse
      have hcc : fgn = true ∨ ch ≠ cch := Classical.byContradiction hcc
      wp_apply_core chan.wp_select_nonblocking_alt [iprop(True)]
          iprop(c_ptr ↦ c ∗ child_ptr ↦ (GoInterface.ok ki) ∗
            parent_ptr ↦ (interface.ok parent : GoInterface) ∗
            ctxField c ↦ (interface.ok parent : GoInterface) ∗ T ∗
            (ctxField c ↦ (interface.ok parent : GoInterface) ∗ T -∗ Φ #()))
          $$ [] [c child parent Hf HT HΦ] []
      · iapply BigSepL2.bigSepL2_singleton.2
        iintro ⟨c, child, parent, Hf, HT, HΦ⟩
        simp only [chan.nonblockingAltClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γch
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact Hch
        iapply isContextDone_nonblocking_receive _ _ _ _ _ $$ Hd
        isplit
        · iintro ⟨#Hpd, #Hcl⟩
          wp_auto
          wp_apply HErrDone $$ Hcl HT as %e %htyped #Hce HT
          wp_apply HCause $$ Hcl HT as %cause %hcne #Hca HT
          ihave #Hca : X.cause (causeOf e cause) $$ []
          · cases cause with
            | nil => exact absurd rfl hcne
            | ok ic => simp only [causeOf]; iexact Hca
          wp_apply Hkc
          · ipureintro; exact htyped
          · iexact Hce
          · iexact Hca
          · iexact Hpd
          iapply HΦ; iframe
        · iframe; try itrivial
      · iframe
      · iintro ⟨c, child, parent, Hf, HT, HΦ⟩ -
        wp_auto
        wp_apply Hpcc $$ %ch %cch %γch %hcc Hd Hcch as %p' %ok %hok #Hfound
        cases ok
        case false =>
          have hfgn : fgn = true := hok rfl
          ihave #Hfp := Hfgn $$ %hfgn
          icases Hfp with ⟨#Hfpar, #Hkd⟩
          ihave #Hfpar' := Hfpar
          iunfold isForeignParentX at Hfpar'
          icases Hfpar' with ⟨-, -, #HErrDone', -, %hty, -⟩
          simp only [childDoneSpec]
          icases Hkd with ⟨%sk, #Hkd⟩
          iunfold doneSpec at Hkd
          wp_auto
          simp only [hty.2, Bool.false_eq_true, ↓reduceIte]
          wp_auto
          ihave #Hi := isInit_access $$ Hpkg
          icases Hi with ⟨#Hgor, -⟩
          wp_apply wp_Add
          iinv Hgor with Hg Hclose
          iapply fupd_mask_intro Std.LawfulSet.empty_subset
          iintro Hmask
          inext
          icases Hg with ⟨%g, Hg⟩
          iexists g
          iframe Hg
          iintro Hg
          imod Hmask with -
          imod Hclose $$ [Hg] with -
          · inext; iexists _; iexact Hg
          imodintro
          wp_auto
          wp_bind (Fork _)
          iapply wp_fork $$ [parent child]
          · inext
            wp_auto
            wp_apply HDone2 as %ch1 %γch1 #Hd1
            wp_apply Hkd as %ch2 %γch2 #Hd2
            ihave #Hch1 := isContextDone_is_chan _ _ _ $$ Hd1
            ihave #Hch2 := isContextDone_is_chan _ _ _ $$ Hd2
            wp_apply_core chan.wp_select_blocking
            iapply BigAndL.bigAndL_cons.2
            isplit
            · simp only [chan.blockingClausePre]
              iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch1, γch1
              isplitr
              · ipureintro; rfl
              isplitr
              · iexact Hch1
              iapply isContextDone_receive _ _ _ _ $$ Hd1
              iintro ⟨#Hpd, #Hcl⟩
              wp_auto
              iunfold errDoneSpec at HErrDone'
              wp_apply HErrDone' $$ Hcl as %e %htyped #Hce
              wp_apply wp_Cause_foreign_closed_of wp_Lock wp_Unlock X parent s $$ [$Hpkg $Hfpar $Hcl]
                as %cause ⟨%hcne, #Hca⟩
              ihave #Hca : X.cause (causeOf e cause) $$ []
              · cases cause with
                | nil => exact absurd rfl hcne
                | ok ic => simp only [causeOf]; iexact Hca
              wp_apply Hkc
              · ipureintro; exact htyped
              · iexact Hce
              · iexact Hca
              · iexact Hpd
              itrivial
            iapply BigAndL.bigAndL_cons.2
            isplit
            · simp only [chan.blockingClausePre]
              iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch2, γch2
              isplitr
              · ipureintro; rfl
              isplitr
              · iexact Hch2
              iapply isContextDone_receive _ _ _ _ $$ Hd2
              iintro -
              wp_auto
              itrivial
            iapply BigAndL.bigAndL_nil.2
            itrivial
          inext
          wp_auto
          iapply HΦ; iframe
        simp only [parentFoundX, ↓reduceIte]
        icases Hfound with ⟨%γp, %Pp', %Xp', #Hp, #Hsp, #HPp⟩
        ihave #Hksp : childCancelSpecX Xp' Pp' (GoInterface.ok ki) $$ []
        · iapply childCancelSpecX_mono X Xp' s.PDone Pp' (GoInterface.ok ki) $$ Hsp HPp
          simp only [childCancelSpecX]
          iexact Hk
        ihave #Hp' := Hp
        iunfold isCancelCtxOfX at Hp'
        icases Hp' with ⟨%Rp, #Hp'⟩
        iunfold isCancelCtxOfRX at Hp'
        icases Hp' with ⟨#Hmup, -, -⟩
        wp_auto
        icases Hmup with ⟨%γm, #Hmup⟩
        wp_apply wp_Lock $$ [$Hmup] as ⟨Hlocked, Hlk⟩
        iunfold cancelCtxLockInv at Hlk
        icases Hlk with ⟨%children, %cause, %od, %closed, Hchildren, Hcause, #Hcau, Hcl, Hod, HR⟩
        cases closed
        · simp only [Bool.false_eq_true, ↓reduceIte]
          icases Hcl with ⟨Hcg, Hchs⟩
          wp_apply wp_err_Load_frag p' _ _ _ false $$ [$Hp Hcg] as %e ⟨Hcg, Hhe⟩
          · unfold closedFrag; simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hcg
          icases Hhe with ⟨%he, -, -⟩
          have he := he (by simp)
          subst he
          wp_auto
          iunfold childrenInv at Hchs
          icases Hchs with (%hnil | ⟨%M, HM, #Hspecs⟩)
          · subst hnil
            rw [show decide (map.nil = map.nil) = true from decide_eq_true rfl]
            wp_pures
            wp_apply (wp_map_make1 (K := GoInterface) (V := Unit) context.canceler.ty
              (go.GoType.StructType [])) as %m HM
            wp_apply (wp_mapInsert context.canceler.ty m (∅ : GMap GoInterface Unit)
              (GoInterface.ok ki) ()) $$ [$HM] as HM
            wp_apply wp_Unlock $$ [$Hmup $Hlocked Hchildren Hcause Hcg HM Hod HR]
            · inext; unfold cancelCtxLockInv
              iexists m, cause, od, false
              simp only [Bool.false_eq_true, ↓reduceIte, named]
              iframe
              iframe Hcau
              unfold closedFrag; simp only [Bool.false_eq_true, ↓reduceIte]
              iframe
              unfold childrenInv
              iright
              iexists _
              iframe HM
              imodintro
              iintro %k %u %hk
              rw [GMap.lookup_insert_eq_iff] at hk
              split at hk
              · rename_i heq; subst heq; iexact Hksp
              · simp at hk
            iapply HΦ; iframe
          · icases ownMap_not_nil_dup _ _ $$ HM with ⟨HM, %hnn'⟩
            rw [show decide (children = map.nil) = false from decide_eq_false hnn']
            wp_pures
            wp_auto
            wp_apply (wp_mapInsert context.canceler.ty children M
              (GoInterface.ok ki) ()) $$ [$HM] as HM
            wp_apply wp_Unlock $$ [$Hmup $Hlocked Hchildren Hcause Hcg HM Hod HR]
            · inext; unfold cancelCtxLockInv
              iexists children, cause, od, false
              simp only [Bool.false_eq_true, ↓reduceIte, named]
              iframe
              iframe Hcau
              unfold closedFrag; simp only [Bool.false_eq_true, ↓reduceIte]
              iframe
              unfold childrenInv
              iright
              iexists _
              iframe HM
              imodintro
              iintro %k %u %hk
              rw [GMap.lookup_insert_eq_iff] at hk
              split at hk
              · rename_i heq; subst heq; iexact Hksp
              · iapply Hspecs $$ %k %u %hk
            iapply HΦ; iframe
        · simp only [↓reduceIte]
          icases Hcl with ⟨#Hclosed, %hch⟩
          wp_apply wp_err_Load_frag p' _ _ _ true $$ [$Hp] as %e ⟨-, Hhe⟩
          · unfold closedFrag; simp only [↓reduceIte]; iexact Hclosed
          icases Hhe with ⟨-, %ht, #Hpd, #Hce⟩
          have ht := ht (by simp)
          ihave #Hce := Hce $$ %(by simp)
          cases e with
          | nil => exact absurd ht id
          | ok ie =>
          wp_auto
          erw [ite_eq_left ht]
          wp_auto
          ihave #Hcau2 := Hcau
          iunfold causeInv at Hcau2
          simp only [↓reduceIte]
          icases Hcau2 with ⟨%hcne, #Hca⟩
          wp_apply Hkc
          · ipureintro; exact ht
          · iapply CtxErrs.sub_err $$ Hsp Hce
          · cases cause with
            | nil => exact absurd rfl hcne
            | ok ic => simp only [causeOf]; iapply CtxErrs.sub_cause $$ Hsp Hca
          · imodintro; iapply HPp; imodintro; iapply Hpd; ipureintro; simp
          wp_apply wp_Unlock $$ [$Hmup $Hlocked Hchildren Hcause Hod HR]
          · inext; unfold cancelCtxLockInv
            iexists children, cause, od, true; simp only [↓reduceIte, named]; iframe; iframe #
            ipureintro; exact hch
          iapply HΦ; iframe
  iintro %Φ ⟨#Hpkg, Hf, HT, Hcase⟩ HΦ
  icases Hcase with (#Hnd | ⟨%X, %s, #Hpar, #Hk⟩ | ⟨%X, %s, #Hpar, #Hk, #Hkd⟩)
  · iapply wp_propagateCancel_nilDone c parent k $$ [$Hpkg $Hf $Hnd]
    inext
    iintro Hf
    iapply HΦ
    iframe
  · ihave #Hpar2 := Hpar
    iunfold isParentX at Hpar2
    icases Hpar2 with ⟨-, #HDone, #HErrDone, -, #HInner⟩
    iapply wp_propagateCancel_X c false X T parent s k $$ [Hf HT] HΦ
    iframe Hf HT
    unfold context.propagateParent
    iframe #
    isplitl []
    · imodintro
      iintro %Φ' #Hcl HT HΦ'
      iapply wp_Cause_closed X T parent s $$ [$Hpkg $Hpar $Hcl $HT]
      inext
      iintro %e ⟨%hne, #Hca, HT⟩
      iapply HΦ' $$ %e %hne Hca HT
    isplitl []
    · imodintro
      iintro %ch %cch %γch - #Hd #Hcch
      ihave #HInner' := HInner
      iunfold innerCancelCtxX at HInner'
      icases HInner' with ⟨%p, %Pp, %Xp, -, #Hp, -, -⟩
      ihave #Hdg := isContextDone_doneGn _ _ _ $$ Hd
      imod cancelCtx_doneFresh _ _ _ _ _ $$ Hp Hdg with #Hfr
      iunfold doneFreshT at Hfr
      icases Hfr with (⟨%cch', #Hcch', %hne⟩ | #Hcl)
      · icombine Hcch Hcch' gives %heq
        imodintro; ileft; ipureintro; rw [heq]; exact hne
      · imod innerCancelCtxX_PDone _ _ _ $$ HInner Hcl with #Hpd
        imodintro; iright; iframe #
    isplitl []
    · imodintro
      iintro %ch %cch %γch %hcc #Hd #Hcch %Φ' HΦ'
      have hcc : ch ≠ cch := hcc.resolve_left (by simp)
      ihave #Hdg := isContextDone_doneGn _ _ _ $$ Hd
      iapply wp_parentCancelCtx_innerX_of wp_VLoad X parent s ch cch hcc $$ []
      · iframe #
      inext
      iintro %p' %Pp' %Xp' #Hp #Hsp #HPp
      iapply HΦ'
      · ipureintro; intro h; cases h
      simp only [parentFoundX, ↓reduceIte]
      iexists s.Done_gn, Pp', Xp'
      iframe #
    · imodintro; iintro %h; cases h
  · ihave #Hpar2 := Hpar
    iunfold isForeignParentX at Hpar2
    icases Hpar2 with ⟨-, #HDone, #HErrDone, -, -, -⟩
    iapply wp_propagateCancel_X c true X T parent s k $$ [Hf HT] HΦ
    iframe Hf HT
    unfold context.propagateParent
    iframe #
    isplitl []
    · imodintro
      iintro %Φ' #Hcl HT HΦ'
      iunfold errDoneSpec at HErrDone
      iapply HErrDone $$ Hcl
      inext
      iintro %e %ht #He
      iapply HΦ' $$ %e %ht He HT
    isplitl []
    · imodintro
      iintro %Φ' #Hcl HT HΦ'
      iapply wp_Cause_foreign_closed_of wp_Lock wp_Unlock X parent s $$ [$Hpkg $Hpar $Hcl]
      inext
      iintro %e ⟨%hne, #Hca⟩
      iapply HΦ' $$ %e %hne Hca HT
    isplitl []
    · imodintro
      iintro %ch %cch %γch %h; cases h
    isplitl []
    · imodintro
      iintro %ch %cch %γch - - - %Φ' HΦ'
      iapply wp_parentCancelCtx_foreign_of wp_VLoad X parent s $$ [$Hpkg $Hpar]
      inext
      iintro %p %ok #Hp
      iapply HΦ'
      · ipureintro; intro _; rfl
      iexact Hp
    · imodintro; iintro -
      itrivial

end proof

end Perennial
