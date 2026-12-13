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

/-- The pure facts of a `valueOfRepr`: its token and its flag's bits. -/
theorem reflect.valueOfRepr_facts {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (xv : reflect.Value) (t : go.GoType) (k : Nat) (x : V) (hk : k < 27) (hk0 : 0 < k) :
    reflect.valueOfRepr (GF := GF) xv t k x ⊢
      ⌜xv.typ_' = go.tok t ∧ xv.flag' ≠ W64 0 ∧ xv.flag' &&& W64 31 = W64 k ∧
        xv.flag' &&& W64 96 = W64 0 ∧ (xv.flag' = W64 k ∨ xv.flag' = W64 k ||| W64 128)⌝ ∗
      reflect.valueOfRepr (GF := GF) xv t k x := by
  have hb := internal.reflectlite.flag_bits k hk hk0
  unfold reflect.valueOfRepr
  iintro H
  icases H with (⟨%hd, %hxv⟩ | ⟨%q, ⟨%hd, %hxv⟩, Hq⟩)
  · subst hxv
    isplitr
    · ipureintro
      exact ⟨rfl, hb.1, hb.2.2.1, hb.2.2.2.2.2.2.1, Or.inl rfl⟩
    ileft
    ipureintro
    exact ⟨hd, rfl⟩
  · subst hxv
    isplitr
    · ipureintro
      exact ⟨rfl, hb.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2.2.1, Or.inr rfl⟩
    iright
    iexists q
    iframe
    ipureintro
    exact ⟨hd, rfl⟩

theorem reflect.Value.Set.wp_proof
    (wp_flag_kind : reflect.flag.kind.spec (GF := GF) (hG := hG))
    (wp_assignTo : reflect.Value.assignTo.spec (GF := GF) (hG := hG))
    (wp_Load : internal.reflectcore.Load.spec (GF := GF) (hG := hG))
    (wp_Store : internal.reflectcore.Store.spec (GF := GF) (hG := hG)) :
    reflect.Value.Set.spec (GF := GF) (hG := hG) := by
  haveI : go.NotInterface go.uintptr := ⟨by simp [go.uintptr]⟩
  intro V _ _ T uT _ _ _ kT l w y xv hkT hi hn hid
  have hlt := reflect.kindOf_lt hkT
  have h20 := internal.reflectlite.kindOf_ne_20 hkT hi
  have hk20 : (W64 kT ||| W64 128 ||| W64 256) &&& W64 31 ≠ W64 20 := by
    have : ∀ k : Nat, k < 27 → k ≠ 20 → (W64 k ||| W64 128 ||| W64 256) &&& W64 31 ≠ W64 20 := by
      decide
    exact this kT hlt h20
  have hb := internal.reflectlite.flag_bits kT hlt (internal.reflectlite.kindOf_pos hkT)
  wp_start as ⟨Hl, Hx⟩
  ihave ⟨%hF, Hx⟩ := reflect.valueOfRepr_facts xv T kT y hlt (internal.reflectlite.kindOf_pos hkT) $$ Hx
  have hf : xv.typ_' = go.tok T ∧ (xv.flag' = W64 kT ∨ xv.flag' = W64 kT ||| W64 128) :=
    ⟨hF.1, hF.2.2.2.2⟩
  have hxf : xv.flag' ≠ W64 0 ∧ xv.flag' &&& W64 96 = W64 0 := ⟨hF.2.1, hF.2.2.2.1⟩
  try wp_auto
  iterate 3 (try wp_meth1)
  iterate 4 ((try dsimp only); (try simp only [hxf.1, hxf.2, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hk20, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto); (try wp_apply wp_flag_kind))
  iterate 3 (try wp_meth1)
  iterate 4 ((try dsimp only); (try simp only [hxf.1, hxf.2, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hk20, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto); (try wp_apply wp_flag_kind))
  iterate 3 (try wp_meth1)
  iterate 4 ((try dsimp only); (try simp only [hxf.1, hxf.2, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1, hk20, decide_true, decide_false, Bool.not_true, Bool.not_false]); (try wp_auto); (try wp_apply wp_flag_kind))
  iterate 2 (try wp_meth1)
  wp_meth1
  wp_apply wp_assignTo kT xv _ _ hkT hid hf.1 hf.2 as %fl %hfl
  unfold reflect.valueOfRepr
  icases Hx with (⟨%hd, %hxv⟩ | ⟨%q, ⟨%hd, %hxv⟩, Hq⟩)
  · subst hxv
    have : fl &&& W64 128 = W64 0 := by rw [hfl]; exact hb.2.2.2.2.1
    try simp only [this]
    try wp_auto
    wp_apply wp_Store.1 l w y hi $$ [$Hl] as Hl
    iapply HΦ
    iexact Hl
  · subst hxv
    have : fl &&& W64 128 = W64 128 := by rw [hfl]; exact hb.2.2.2.2.2.1
    try simp only [this]
    try wp_auto
    wp_apply wp_Load.1 q (DFrac.own 1) y hi hn $$ [$Hq] as Hq
    wp_apply wp_Store.1 l w y hi $$ [$Hl] as Hl
    iapply HΦ
    iexact Hl

end proof

end Perennial
