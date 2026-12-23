/-
The proof of `internal.strconv.dboxFtoa64`.
-/
module

public import Perennial.Spec.internal.strconv.dboxFtoa64
public import Perennial.Spec.internal.strconv.mulLog10_2
public import Perennial.Spec.internal.strconv.mulLog10_2MinusLog10_4Over3
public import Perennial.Spec.internal.strconv.dboxPow64
public import Perennial.Spec.internal.strconv.dboxRange64
public import Perennial.Spec.internal.strconv.dboxRoundUp64
public import Perennial.Spec.internal.strconv.dboxParity64
public import Perennial.Spec.internal.strconv.dboxMulPow64
public import Perennial.Spec.internal.strconv.dboxDelta64
public import Perennial.Spec.internal.strconv.trimZeros
public import Perennial.Spec.internal.strconv.dboxDigits

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem internal.strconv.dboxFtoa64.wp_proof
    (wp_mulLog10_2 : internal.strconv.mulLog10_2.spec (GF := GF) (hG := hG))
    (wp_mulLog10_2MinusLog10_4Over3 : internal.strconv.mulLog10_2MinusLog10_4Over3.spec
      (GF := GF) (hG := hG))
    (wp_dboxPow64 : internal.strconv.dboxPow64.spec (GF := GF) (hG := hG))
    (wp_dboxRange64 : internal.strconv.dboxRange64.spec (GF := GF) (hG := hG))
    (wp_dboxRoundUp64 : internal.strconv.dboxRoundUp64.spec (GF := GF) (hG := hG))
    (wp_dboxParity64 : internal.strconv.dboxParity64.spec (GF := GF) (hG := hG))
    (wp_dboxMulPow64 : internal.strconv.dboxMulPow64.spec (GF := GF) (hG := hG))
    (wp_dboxDelta64 : internal.strconv.dboxDelta64.spec (GF := GF) (hG := hG))
    (wp_trimZeros : internal.strconv.trimZeros.spec (GF := GF) (hG := hG))
    (wp_dboxDigits : internal.strconv.dboxDigits.spec (GF := GF) (hG := hG)) :
    internal.strconv.dboxFtoa64.spec (GF := GF) (hG := hG) := by
  intro d dv xs m n dn hx hn
  obtain ⟨hk1, hk2, hb1, hb2⟩ := internal.strconv.beta_all n hn
  generalize internal.strconv.expOf n = e at *
  wp_start as ⟨Hd, Hs⟩
  wp_auto
  cases dn <;> wp_if_destruct
  · -- the mantissa `2^52` of a normal number, whose lower neighbour is nearer
    wp_apply wp_mulLog10_2MinusLog10_4Over3
    wp_apply wp_dboxPow64 _ _ hk2 as %φ -
    wp_apply wp_dboxRange64 _ _ hb2 as %r1 %r2 -
    repeat' first
      | wp_apply wp_dboxRoundUp64 _ _ hb2 as %r3 -
      | wp_apply wp_trimZeros _ as %r7 %r8 -
      | (wp_apply wp_dboxDigits d dv xs _ _ hx $$ [$Hd $Hs] as H; iapply HΦ; iexact H)
      | wp_if_destruct
  all_goals
    wp_apply wp_mulLog10_2
    wp_apply wp_dboxPow64 _ _ hk1 as %φ -
    (wp_apply wp_shiftCount_int _ $$ []; · ipureintro; exact hb1.1)
    wp_apply wp_dboxMulPow64 _ _ as %r4 %b4 -
    wp_apply wp_dboxDelta64 _ _ hb1 as %r5 -
    repeat' first
      | wp_apply wp_dboxParity64 _ _ _ hb1 as %b5 %b6 -
      | wp_apply wp_trimZeros _ as %r7 %r8 -
      | (wp_apply wp_dboxDigits d dv xs _ _ hx $$ [$Hd $Hs] as H; iapply HΦ; iexact H)
      | wp_if_destruct
      | (cases b4 <;> wp_auto)

end proof

end Perennial
