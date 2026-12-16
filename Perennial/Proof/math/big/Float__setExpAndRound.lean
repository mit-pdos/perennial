/- Proof of math/big.Float.setExpAndRound. -/
module

public import Perennial.Spec.math.big.Float__setExpAndRound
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

theorem math.big.Float.setExpAndRound.wp_proof
    (round : math.big.Float.round.spec (GF := GF) (hG := hG)) :
    math.big.Float.setExpAndRound.spec (GF := GF) (hG := hG) := fun z x a ws n h mode prec hn bound => by
  wp_start as ⟨Hz,Hm⟩
  wp_auto
  rw [decide_eq_false (by word)]
  wp_auto
  rw [decide_eq_false (by word)]
  unfold finite
  wp_auto
  have pad := h.padding
  wp_apply round.1 z x { a with form' := W8 1, exp' := W32 (sint.Z n) } ws h rfl mode prec
    (by omega) $$ [$Hz $Hm] as ⟨Hz,Hm⟩
  rw [show (n.toNat : Int) = sint.Z n by word]
  iapply HΦ; iframe

end proof

end Perennial
