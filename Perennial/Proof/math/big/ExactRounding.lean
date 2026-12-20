/- Exact rounding of a normalized integer in Float.SetInt. -/
module

public import Perennial.Spec.math.big.Float__round

public import Perennial.Proof.math.big.IntegerMantissa
public import Perennial.Spec.math.big.nat__bit
public import Perennial.Spec.math.big.nat__sticky

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 5000000 in
theorem wp_exactRound
    (bit : nat.bit.spec (GF := GF) (hG := hG))
    (sticky : nat.sticky.spec (GF := GF) (hG := hG)) :
    exactRound (GF := GF) (hG := hG) := fun z x a ws h form mode prec size => by
  wp_start as ⟨Hz,Hm⟩
  ihave %len := ownSlice_len $$ Hm
  wp_auto
  unfold Exact finite
  wp_auto
  rw [decide_eq_true form]
  wp_auto
  wp_if_destruct
  · iapply HΦ; iframe
  wp_method_call; wp_auto
  let bits := W32 (sint.Z a.mant'.len) * W32 64
  let r := W64 (uint.Z (bits - a.prec' - W32 1))
  have hb : bits.toNat = 64*ws.length := by unfold bits; word
  have hp : a.prec'.toNat < 64*ws.length := by word
  have hr : r.toNat+1 = 64*ws.length - a.prec'.toNat := by unfold r; word
  have pad := h.padding
  have pp : x.log2+1 ≤ a.prec'.toNat := by rw [prec]; exact Nat.le_max_left _ _
  obtain ⟨rb,sb⟩ := h.exact r.toNat (by omega)
  wp_apply bit a.mant' ws _ r $$ [$Hm] as Hm
  rw [rb]
  wp_auto
  wp_method_call; wp_auto
  wp_apply sticky a.mant' ws _ r h.normal $$ [$Hm] as Hm
  rw [ite_eq_left sb]

  let n := (a.prec' + W32 63) / W32 64
  have nn : n.toNat = ws.length := by
    unfold n
    rw [BitVec.toNat_udiv,show (W32 64).toNat = 64 by decide,
      show (a.prec'+W32 63).toNat = a.prec'.toNat + 63 by word]
    omega
  rw [decide_eq_false (show ¬ uint.Z n < uint.Z (W32 (sint.Z a.mant'.len)) by word)]
  wp_auto
  have lenpos := h.length_pos
  have idx : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z a.mant'.len := by word
  rw [ite_eq_left idx]; wp_auto
  rw [ite_eq_left idx]
  let v := ws[0]
  have get : ws[0]? = some v := List.getElem?_eq_getElem lenpos
  wp_apply wp_load_slice_index a.mant' (sint.Z (W64 0)) ws _ v idx.1 $$ [Hm] as Hm
  · iframe; ipureintro; exact get
  let k := W64 (uint.Z (n * W32 64 - a.prec'))
  have hk : k.toNat = 64*ws.length - a.prec'.toNat := by unfold k; word
  wp_auto
  rw [h.clear k v get (by omega)]
  wp_apply wp_store_slice_index a.mant' (sint.Z (W64 0)) ws v $$ [Hm] as Hm
  · iframe; ipureintro; word
  have same : ws.set 0 v = ws := by cases ws <;> simp_all only [List.set_nil,List.getElem?_cons_zero,Option.some.injEq,List.set_cons_zero]
  rw [same]
  iapply HΦ; iframe

end Perennial.math.big
