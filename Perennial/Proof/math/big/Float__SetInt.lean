/- Proof of math/big.Float.SetInt. -/
module

public import Perennial.Spec.math.big.Float__SetInt
public import Perennial.Spec.math.big.Int__BitLen
public import Perennial.Spec.math.big.nat__set
public import Perennial.Spec.math.big.fnorm
public import Perennial.Spec.math.big.Float__setExpAndRound
public import Perennial.Golang.Theory.MinMax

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

set_option maxHeartbeats 4000000 in
theorem math.big.Float.SetInt.wp_proof
    (bitlen : math.big.Int.BitLen.spec (GF := GF) (hG := hG))
    (set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (norm : math.big.fnorm.spec (GF := GF) (hG := hG))
    (exp : math.big.Float.setExpAndRound.spec (GF := GF) (hG := hG)) :
    math.big.Float.SetInt.spec (GF := GF) (hG := hG) := fun z p x nz bound => by
  wp_start as ⟨Hz,Hp⟩
  wp_auto
  wp_apply bitlen p x $$ [$Hp] as %n ⟨Hp,%hn⟩
  rw [ite_eq_right nz] at hn
  let bits := W32 (sint.Z n)
  let prec := if uint.Z (W32 64) < uint.Z bits then bits else W32 64
  have hb : bits.toNat = x.natAbs.log2 + 1 := by unfold bits; word
  have hp : prec.toNat = Nat.max (x.natAbs.log2+1) 64 := by
    change prec.toNat = Max.max (x.natAbs.log2+1) 64
    unfold prec; split
    · rw [Nat.max_eq_left (by word),hb]
    · rw [Nat.max_eq_right (by word)]; rfl
  iunfold ownInt at Hp
  icases Hp with ⟨%a,%ws,Hp,Hws,Hc,%hx,%hw⟩
  have nonneg := natValue_nonneg ws
  have pos : 0 < natValue ws := by split at hx <;> omega
  have val : (x.natAbs : Int) = natValue ws := by split at hx <;> omega
  have sign : a.neg' = decide (x < 0) := by
    cases e : a.neg' <;> rw [e] at hx <;> simp at hx ⊢ <;> omega
  have ne : 0 < ws.length := by
    cases ws with
    | nil => simp [natValue] at pos
    | cons => exact Nat.zero_lt_succ _
  ihave %len := ownSlice_len $$ Hws
  unfold Exact
  wp_apply wp_max_uint32 bits (W32 64)
  rw [decide_eq_false (by word)]
  wp_auto
  wp_method_call; wp_auto
  have copy := set slice.nil [] a.abs' ws (some (DFrac.own 1)) (by simp [sameInput]) slice.nil rfl rfl
  simp only [operand] at copy
  wp_apply copy $$ [$Hws] as %m ⟨Hm,Hmc,-,Hws⟩
  · isplitr; · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply norm m ws ne hw.1 $$ [$Hm] as %s ⟨%rs,Hm,%hs,%eq,%hi⟩
  have mant := IntegerMantissa.of_shift (x := x.natAbs) (by omega) s.toNat hs
    (by rw [val]; exact eq) hi

  let temp := math.big.Float.mk prec (W8 0) (W8 0) (W8 0) a.neg' m (W32 0)
  let e := W64 (uint.Z bits)
  have he : e.toNat = x.natAbs.log2+1 := by unfold e; word
  simp only [show Perennial.zero_val math.big.Float = math.big.Float.mk (W32 0) (W8 0) (W8 0) (W8 0) false slice.nil (W32 0) from rfl]
  wp_apply exp z x.natAbs (math.big.Float.mk prec (W8 0) (W8 0) (W8 0) a.neg' m (W32 0)) rs e mant rfl hp he (by omega) $$ [$Hz $Hm] as ⟨Hz,Hm⟩
  iapply HΦ
  isplitr [Hp Hws Hc]
  · unfold exactFloat
    iexists {temp with form' := W8 1, exp' := W32 e.toNat, acc' := W8 0},rs
    iframe; ipureintro
    exact ⟨mant,sign,rfl,rfl,rfl,hp,by dsimp; word⟩
  unfold ownInt; iexists a,ws; iframe; ipureintro; exact ⟨hx,hw⟩

end proof

end Perennial
