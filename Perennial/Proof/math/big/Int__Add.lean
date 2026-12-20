/-
The proof of `math/big.Int.Add`.
-/
module

public import Perennial.Spec.math.big.Int__Add
public import Perennial.Proof.math.big.Arithmetic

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

theorem math.big.Int.Add.wp_proof
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.Int.Add.spec (GF := GF) (hG := hG) := fun p q r x y => by
  iintro %Φ ⟨#Hpkg, H⟩ HΦ
  ihave H := arithmetic_binary p q r x y $$ H
  wp_apply math.big.wp_add_framed wp_cmp wp_add wp_sub p q r x y (keptInputs p q r x y) $$ [$H] as H
  iapply HΦ
  iexact H

end proof

end Perennial
