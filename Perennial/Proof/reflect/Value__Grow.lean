/-
The proof of `reflect.Value.Grow`.
-/
module

public import Perennial.Spec.reflect.Value__Grow
public import Perennial.Spec.reflect.Value__grow_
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

theorem reflect.Value.Grow.wp_proof
    (wp_grow : reflect.Value.grow.spec (GF := GF) (hG := hG)) :
    reflect.Value.Grow.spec (GF := GF) (hG := hG) := by
  intro V _ _ S E _ _ _ v q s xs n htyp hptr hf hn hov
  have hb : v.flag' &&& W64 96 = W64 0 ∧ v.flag' &&& W64 256 ≠ W64 0 ∧
      v.flag' &&& W64 31 = W64 23 := by
    have h : (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 96 = W64 0 ∧
        (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 256 ≠ W64 0 ∧
        (W64 23 ||| W64 128 ||| W64 256 : w64) &&& W64 31 = W64 23 := by decide
    rw [hf]; exact h
  wp_start as ⟨Hq, Hs, Hcap⟩
  try wp_auto
  iterate 6 ((try wp_meth1); (try dsimp only); (try simp only [hb.1, hb.2.1, hb.2.2, decide_true, decide_false, Bool.not_true, Bool.not_false, ne_eq, not_false_eq_true]); (try wp_auto))
  wp_method_call; wp_call
  unfold Slice'
  try wp_auto
  try simp only [hb.2.2]
  try wp_auto
  wp_method_call
  try wp_auto
  wp_apply wp_grow (V := V) v q s xs n htyp hptr hn hov $$ [$Hq $Hs $Hcap] as %s' H
  try wp_auto
  iapply HΦ
  iexact H

end proof

end Perennial
