/-
The proof of `math/big.lehmerUpdate`.
-/
module

public import Perennial.Spec.math.big.lehmerUpdate
public import Perennial.Spec.math.big.mulW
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

theorem math.big.lehmerUpdate.wp_proof
    (wp_mulW : math.big.mulW.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_add : math.big.nat.add.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.nat.sub.spec (GF := GF) (hG := hG)) :
    math.big.lehmerUpdate.spec (GF := GF) (hG := hG) :=
    fun a b q r x y u v u0 u1 v0 v1 even => by
  wp_start as ⟨Ha, Hb, Hq, Hr⟩
  ihave Ha := signed_of_own a x $$ Ha
  ihave Hb := signed_of_own b y $$ Hb
  ihave %qb := signedInt_ne q b u y $$ [$Hq $Hb]
  ihave %ra := signedInt_ne r a v x $$ [$Hr $Ha]
  have mv := wp_mulW q b u y even v0
  have mu := wp_mulW r a v x even u1
  have mx := wp_mulW a a x x (!even) u0
  have my := wp_mulW b b y y (!even) v1
  simp only [qb, ra, ↓reduceIte] at mv mu mx my
  wp_auto
  wp_apply mv $$ [$Hb $Hq] as ⟨Hq, Hb⟩
  wp_apply mu $$ [$Ha $Hr] as ⟨Hr, Ha⟩
  wp_apply mx $$ [$Ha] as ⟨Ha, -⟩
  wp_apply my $$ [$Hb] as ⟨Hb, -⟩
  ihave Hx := arithmetic_signed a q _ _ $$ [$Ha $Hq]
  ihave Hy := arithmetic_signed b r _ _ $$ [$Hb $Hr]
  wp_apply wp_add_framed wp_cmp wp_add wp_sub a a q _ _ _ $$ [$Hx] as ⟨Ha, Hq⟩
  wp_apply wp_add_framed wp_cmp wp_add wp_sub b b r _ _ _ $$ [$Hy] as ⟨Hb, Hr⟩
  iapply HΦ
  iframe

end proof

end Perennial
