/- The proof of `math/big.nat.probablyPrimeLucas`. -/
module

public import Perennial.Spec.math.big.nat__probablyPrimeLucas
public import Perennial.Proof.math.big.BinaryProducts
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.Int__Mod
public import Perennial.Spec.math.big.Int__Set
public import Perennial.Spec.math.big.Int__Rsh
public import Perennial.Spec.math.big.nat__sqrt
public import Perennial.Spec.math.big.nat__mul
public import Perennial.Spec.math.big.nat__sqr
public import Perennial.Spec.math.big.nat__div
public import Perennial.Spec.math.big.nat__cmp
public import Perennial.Spec.math.big.nat__add
public import Perennial.Spec.math.big.nat__sub
public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Spec.math.big.nat__lsh
public import Perennial.Spec.math.big.nat__trailingZeroBits
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.big.nat__bit
public import Perennial.Spec.math.big.nat__setWord
public import Perennial.Spec.math.big.alias
public import Perennial.Spec.math.big.nat__make
public import Perennial.Spec.math.big.nat__norm
public import Perennial.Spec.math.big.nat__mulAddWW
public import Perennial.Spec.math.big.basicMul
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__restore
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.addTo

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

theorem math.big.nat.probablyPrimeLucas.wp_proof
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_Mod : math.big.Int.Mod.spec (GF := GF) (hG := hG))
    (wp_Set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (wp_Rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (wp_sqrt : math.big.nat.sqrt.spec (GF := GF) (hG := hG))
    (wp_mul : math.big.nat.mul.spec (GF := GF) (hG := hG))
    (wp_sqr : math.big.nat.sqr.spec (GF := GF) (hG := hG))
    (wp_div : math.big.nat.div.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG))
    (wp_rsh : math.big.nat.rsh.spec (GF := GF) (hG := hG))
    (wp_lsh : math.big.nat.lsh.spec (GF := GF) (hG := hG))
    (wp_trailingZeroBits : math.big.nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (wp_bitLen : math.big.nat.bitLen.spec (GF := GF) (hG := hG))
    (wp_bit : math.big.nat.bit.spec (GF := GF) (hG := hG))
    (wp_setWord : math.big.nat.setWord.spec (GF := GF) (hG := hG))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : math.big.nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : math.big.basicMul.spec (GF := GF) (hG := hG))
    (wp_getStack : math.big.getStack.spec (GF := GF) (hG := hG))
    (wp_free : math.big.stack.free.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG)) :
    math.big.nat.probablyPrimeLucas.spec (GF := GF) (hG := hG) := by
  refine math.big.wp_lucasFor (P := fun _ => True)
    (by simp)
    (math.big.wp_jacobiArgsFor (P := fun _ => True)
      (by simp) wp_set (fun p q r x y h _ => wp_Mod p q r x y h) wp_Set wp_cmp wp_Rsh wp_trailingZeroBits)
    ?_ (math.big.binaryMul.of_mul wp_mul) ?_ (math.big.binarySqr.of_sqr wp_sqr)
    (math.big.magnitudeDiv.unrestricted wp_div)
    wp_cmp wp_add wp_sub wp_rsh wp_lsh wp_trailingZeroBits wp_bitLen wp_bit wp_setWord
  · intro p n z x zs xs dx ax nx _
    exact wp_sqrt p n z x zs xs dx ax nx
  · intro p n z x y zs xs a dx dy ax ay
    apply math.big.wp_magnitudeMulBackingAt wp_alias wp_make wp_norm wp_mulAddWW wp_basicMul
      wp_getStack wp_free wp_save wp_restore wp_nat wp_addTo p n z x y zs xs [a] dx dy ax ay
    intro h; simp at h; omega

end proof

end Perennial
