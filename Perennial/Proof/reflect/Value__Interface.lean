/-
The proof of `reflect.Value.Interface`.
-/
module

public import Perennial.Spec.reflect.Value__Interface
public import Perennial.Proof.reflect.HoldsLemmas
public import Perennial.Proof.reflect.DirectIface
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.reflect.isDirectIface
public import Perennial.Spec.internal.reflectcore.Load

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : reflect.Assumptions]

theorem reflect.Value.Interface.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_isDirectIface : reflect.isDirectIface.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG)) :
    reflect.Value.Interface.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v T l htyp hptr hk hf
    have h0 : v.flag' ≠ W64 0 := by intro h; rw [h] at hk; simp at hk
    have hro : v.flag' &&& W64 96 = W64 0 := by
      rw [show W64 96 = W64 736 &&& W64 96 by decide, ← BitVec.and_assoc, hf]; simp
    have hm : v.flag' &&& W64 512 = W64 0 := by
      rw [show W64 512 = W64 736 &&& W64 512 by decide, ← BitVec.and_assoc, hf]; simp
    have hi : v.flag' &&& W64 128 = W64 0 := by
      rw [show W64 128 = W64 736 &&& W64 128 by decide, ← BitVec.and_assoc, hf]; simp
    wp_start as #Hinit
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_apply wp_flag_kind
    rw [hk]
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_method_call; wp_call
    wp_auto
    rw [htyp]
    unfold go.tok
    wp_apply wp_isDirectIface 1 (go.PointerType T) null true
      (reflect.directIfaceN_of_kind (u := go.PointerType T) (k := 22) 0 (by simp [go.kindOf]) (by omega)
        (by omega))
    simp only [hi, decide_true, Bool.not_true, Bool.true_eq_false, decide_false]
    wp_auto
    rw [hptr]
    iapply HΦ
    itrivial
  · intro v P E _ _ q dq l htyp hptr hk hf hi
    have h0 : v.flag' ≠ W64 0 := by intro h; rw [h] at hk; simp at hk
    have hro : v.flag' &&& W64 96 = W64 0 := by
      rw [show W64 96 = W64 608 &&& W64 96 by decide, ← BitVec.and_assoc, hf]; simp
    have hm : v.flag' &&& W64 512 = W64 0 := by
      rw [show W64 512 = W64 608 &&& W64 512 by decide, ← BitVec.and_assoc, hf]; simp
    wp_start as Hq
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_apply wp_flag_kind
    rw [hk]
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_method_call; wp_call
    wp_auto
    rw [htyp]
    unfold go.tok
    wp_apply wp_isDirectIface 1 P null true
      (reflect.directIfaceN_of_kind (t := P) (u := go.PointerType E) (k := 22) 0
        (by simp [go.kindOf]) (by omega) (by omega))
    simp only [hi, decide_false, Bool.not_false, decide_true]
    wp_auto
    rw [hptr]
    wp_apply wp_Load.1 (T := P) (Tu := go.PointerType E) q dq l rfl rfl $$ [$Hq] as Hq
    iapply HΦ
    iexact Hq
  · intro v V _ _ T u _ _ n d dq x hni hd hro
    have hu : _root_.Perennial.underlying T = u := go.is_underlying
    wp_start as H
    iunfold Value.holds at H
    icases H with ⟨%h, H⟩
    have h' := h
    obtain ⟨htyp, ⟨k, hkind, hk⟩, hm⟩ := h
    rw [hu] at hkind
    have hkl := kindOf_lt hkind
    have hk20 : k ≠ 20 := by
      rintro rfl
      rw [show go.isInterfaceType u = true from isInterface_of_kind hkind] at hni
      cases hni
    have hnn := (not_interface_of_kind hkind hk20).2
    have hk20' : W64 k ≠ W64 20 := by
      have : ∀ k : Nat, k < 27 → k ≠ 20 → W64 k ≠ W64 20 := by decide
      exact this k hkl hk20
    have h0 : v.flag' ≠ W64 0 := by
      intro h
      rw [h, show (W64 0 &&& W64 31 : w64) = W64 0 by decide] at hk
      exact (kindFlag_ne_zero k (kindOf_pos hkind) hkl).1 hk.symm
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_apply wp_flag_kind
    rw [hk, decide_eq_false hk20']
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_method_call; wp_call
    wp_auto
    rw [htyp]
    unfold go.tok
    wp_apply wp_isDirectIface n T null d hd
    icases H with (%hdir | ⟨%q, %hq, Hq⟩)
    · obtain ⟨⟨n', hn'⟩, h128, hptr⟩ := hdir
      obtain rfl := directIfaceN_det hd hn'
      wp_auto
      try simp only [h128, _root_.decide_true, Bool.not_true, Bool.true_eq_false, _root_.decide_false]
      wp_auto
      rw [hptr]
      iapply HΦ
      unfold Value.holds
      isplitr
      · ipureintro; exact h'
      ileft
      ipureintro
      exact ⟨⟨n', hn'⟩, h128, hptr⟩
    · cases d
      all_goals
        wp_auto
        try simp only [hq.1, _root_.decide_false, Bool.not_false, _root_.decide_true, Bool.not_true]
        wp_auto
        rw [hq.2]
        wp_apply wp_Load.1 (T := T) (Tu := u) q dq x hni hnn $$ [$Hq] as Hq
        iapply HΦ
        unfold Value.holds
        isplitr
        · ipureintro; exact h'
        iright
        iexists q
        iframe Hq
        ipureintro
        exact hq
  · intro v Y _ _ T elems _ _ q dq y i hy hptr hk hf
    have h0 : v.flag' ≠ W64 0 := by intro h; rw [h] at hk; simp at hk
    have hro : v.flag' &&& W64 96 = W64 0 := by
      rw [show W64 96 = W64 608 &&& W64 96 by decide, ← BitVec.and_assoc, hf]; simp
    have hm : v.flag' &&& W64 512 = W64 0 := by
      rw [show W64 512 = W64 608 &&& W64 512 by decide, ← BitVec.and_assoc, hf]; simp
    wp_start as Hq
    wp_auto
    wp_func_call; wp_call
    wp_auto
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_if_destruct <;> try (first | exact absurd Hif ‹_› | exact absurd ‹_› Hif)
    wp_apply wp_flag_kind
    rw [hk]
    wp_auto
    wp_func_call; wp_call
    wp_auto
    rw [hptr]
    wp_apply wp_Load.2 (T := T) q dq y i hy $$ [$Hq] as Hq
    iapply HΦ
    iexact Hq

end proof

end Perennial
