/-
The proof of `math/big.Int.SetUint64`.
-/
module

public import Perennial.Spec.math.big.Int__SetUint64
public import Perennial.Spec.math.big.nat__setUint64

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

theorem math.big.Int.SetUint64.wp_proof
    (wp_setUint64 : math.big.nat.setUint64.spec (GF := GF) (hG := hG)) :
    math.big.Int.SetUint64.spec (GF := GF) (hG := hG) := fun p z x => by
  wp_start as H
  unfold ownInt
  icases H with ⟨%a, %ws, Hp, Hws, Hc, -⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_setUint64 $$ [$Hws $Hc] as %r ⟨Hr, Hrc, -⟩
  iapply HΦ
  iexists _, _
  iframe
  ipureintro
  by_cases hx : x = W64 0
  · subst x; simp [natValue, natNormalized]
  simp only [natValue, natNormalized, List.getLast?_singleton, ne_eq, Option.some.injEq,
      hx, not_false_eq_true, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil, and_true, false_implies]
  word

end proof

end Perennial
