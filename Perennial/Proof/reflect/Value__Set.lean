/-
The proof of `reflect.Value.Set`.
-/
module

public import Perennial.Spec.reflect.Value__Set
public import Perennial.Spec.reflect.flag__kind
public import Perennial.Spec.reflect.Value__assignTo
public import Perennial.Spec.internal.reflectcore.Load
public import Perennial.Spec.internal.reflectcore.Store
public import Perennial.Proof.internal.reflectlite.Base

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

theorem reflect.Value.Set.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_assignTo : reflect.Value.assignTo.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_Store : internal.reflectcore.Store.spec (GF := GF) (hG := hG)) :
    reflect.Value.Set.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ T uT _ _ _ kT l w y xv dq hkT hi hn hid
  have hlt := reflect.kindOf_lt hkT
  have h20 := internal.reflectlite.kindOf_ne_20 hkT hi
  have hk20 : (W64 kT ||| W64 128 ||| W64 256) &&& W64 31 ≠ W64 20 := by
    have : ∀ k : Nat, k < 27 → k ≠ 20 → (W64 k ||| W64 128 ||| W64 256) &&& W64 31 ≠ W64 20 := by
      decide
    exact this kT hlt h20
  have hb := internal.reflectlite.flag_bits kT hlt (internal.reflectlite.kindOf_pos hkT)
  wp_start as ⟨Hl, Hx, %hro⟩
  ihave %hF := reflect.Value.holds_kind hkT $$ Hx
  have hnz : xv.flag' ≠ W64 0 := by
    intro h0
    have h31 := hF.2.1
    rw [h0] at h31
    exact hb.1 (h31.symm.trans (show (W64 0 : w64) &&& W64 31 = W64 0 by decide))
  have hxf : xv.flag' ≠ W64 0 ∧ xv.flag' &&& W64 96 = W64 0 := ⟨hnz, hro⟩
  try wp_auto
  wp_meth1
  iterate 4 ((try dsimp only); (try simp only [hxf.1, hxf.2, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hk20, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto); (try wp_apply wp_flag_kind))
  wp_meth1
  iterate 4 ((try dsimp only); (try simp only [hxf.1, hxf.2, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hk20, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto); (try wp_apply wp_flag_kind))
  wp_meth1
  iterate 4 ((try dsimp only); (try simp only [hxf.1, hxf.2, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hk20, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto); (try wp_apply wp_flag_kind))
  wp_apply wp_assignTo kT xv _ _ hkT hid hF.1 hF.2.2 hro as %fl %hfl
  unfold reflect.Value.holds
  icases Hx with ⟨%hv, (%hd | ⟨%q, %hq, Hq⟩)⟩
  · have : fl &&& W64 128 = W64 0 := by rw [hfl]; exact hd.2.1
    try simp only [this, hd.2.2]
    try wp_auto
    wp_apply wp_Store.1 l w y hi $$ [$Hl] as Hl
    iapply HΦ
    iframe Hl
    isplitr
    · ipureintro; exact hv
    ileft; ipureintro; exact ⟨hd.1, hd.2.1, trivial⟩
  · have h128 : xv.flag' &&& W64 128 = W64 128 := by
      have h := hq.1
      revert h
      rw [show W64 128 = BitVec.twoPow 64 7 by decide, BitVec.and_twoPow]
      split
      · intro _; rfl
      · intro h; exact absurd rfl h
    have : fl &&& W64 128 = W64 128 := by rw [hfl]; exact h128
    try simp only [this, hq.2]
    try wp_auto
    wp_apply wp_Load.1 q dq y hi hn $$ [$Hq] as Hq
    wp_apply wp_Store.1 l w y hi $$ [$Hl] as Hl
    iapply HΦ
    iframe Hl
    isplitr
    · ipureintro; exact hv
    iright
    iexists q
    isplitr
    · ipureintro; exact ⟨hq.1, rfl⟩
    iexact Hq

end proof

end Perennial
