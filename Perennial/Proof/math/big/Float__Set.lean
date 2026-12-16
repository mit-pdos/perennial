/- Proof of math/big.Float.Set. -/
module

public import Perennial.Spec.math.big.Float__Set
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.Float__round

@[expose] public section

noncomputable section

namespace Perennial

open math.big
open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.Float.Set.wp_proof
    (set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (round : math.big.Float.round.spec (GF := GF) (hG := hG)) :
    math.big.Float.Set.spec (GF := GF) (hG := hG) := fun z p a ws norm pos size form prec bound => by
  wp_start as ⟨Hz,Hp,Hm⟩
  have ne : binary64Target ≠ a := by
    intro h
    rw [← h] at form; exact (by decide : W8 0 ≠ W8 1) form
  by_cases eq : z = p
  · subst z
    icombine Hz Hp gives %h
    exact (ne h).elim
  unfold binary64Target
  wp_auto
  unfold Exact finite
  wp_auto
  rw [decide_eq_false eq]; wp_auto
  rw [decide_eq_true form]; wp_auto
  wp_method_call; wp_auto
  have copy := set slice.nil [] a.mant' ws (some (DFrac.own 1)) (by simp [sameInput]) slice.nil rfl rfl
  simp only [operand] at copy
  wp_apply copy $$ [$Hm] as %m ⟨Hn,Hc,-,Hm⟩
  · isplitr; · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [decide_eq_true (by word)]
  wp_auto
  dsimp only
  wp_apply round.2 z (math.big.Float.mk (W32 53) (W8 0) (W8 0) a.form' a.neg' m a.exp') ws norm pos size
    form rfl rfl bound $$ [$Hz $Hn $Hc] as Hr
  iapply HΦ; iframe

end proof

end Perennial
