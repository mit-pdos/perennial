/-
The proof of `math/big.mulAddWWW_g`.
-/
module

public import Perennial.Spec.math.big.mulAddWWW_g
public import Perennial.Proof.math.big.Product
public import Perennial.Spec.math.bits.Mul
public import Perennial.Spec.math.bits.Add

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

theorem math.big.mulAddWWW_g.wp_proof
    (wp_Mul : math.bits.Mul.spec (GF := GF) (hG := hG))
    (wp_Add : math.bits.Add.spec (GF := GF) (hG := hG)) :
    math.big.mulAddWWW_g.spec (GF := GF) (hG := hG) := fun x y a => by
  wp_start
  wp_auto
  wp_apply wp_Mul x y
  wp_apply wp_Add (x * y) a (W64 0) (by decide) as %lo %c %hc
  iapply HΦ
  ipureintro
  simpa only [show uint.Z (W64 0) = 0 from rfl, Int.add_zero] using
    product_carry x y (W64 0) a _ _ c lo
      (by rw [split_product, show uint.Z (W64 0) = 0 from rfl, Int.add_zero]) hc.2

end proof

end Perennial
