/-
The proof of `math/big.nat.modW`.
-/
module

public import Perennial.Spec.math.big.nat__modW
public import Perennial.Spec.math.big.divWVW
public import Perennial.Proof.math.big.Make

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

theorem math.big.nat.modW.wp_proof
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_divWVW : math.big.divWVW.spec (GF := GF) (hG := hG)) :
    math.big.nat.modW.spec (GF := GF) (hG := hG) := fun x xs dq y hy => by
  wp_start as Hx
  ihave %hx := ownSlice_len $$ Hx
  ihave %hb := words_bound $$ Hx
  unfold maxAddr at hb
  wp_auto
  wp_method_call
  wp_auto
  ihave Hs : (slice.nil ↦* ([] : List w64) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hc : (ownSliceCap w64 slice.nil (DFrac.own 1) : IProp GF) $$ []
  · iapply ownSliceCap_nil
  wp_apply math.big.wp_make_owned wp_make slice.nil [] x.len hx.2 (.inr (by omega)) slice.nil rfl rfl
    $$ [$Hs $Hc] as %z ⟨%zs, Hz, -, -, -, %hr⟩
  ihave %hz := ownSlice_len $$ Hz
  have le : xs.length = zs.length := by word
  ihave HH : (otherWords z x xs dq ∗ (otherWords z x xs dq -∗ x ↦*{dq} xs) ∗
      ⌜x.ptr = z.ptr → xs = zs⌝ ∗ z ↦* zs : IProp GF) $$ [Hx Hz]
  · unfold otherWords
    by_cases hp : x.ptr = z.ptr
    · rw [ite_eq_left hp]
      by_cases h : 0 < zs.length
      · ihave %hne := words_ne z x zs xs dq h (by omega) $$ [$Hz $Hx]
        contradiction
      iframe Hz
      isplitl
      · iintro _; iframe
      ipureintro
      intro _
      rw [List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega),
        List.eq_nil_of_length_eq_zero (show zs.length = 0 by omega)]
    rw [ite_eq_right hp]
    iframe Hx Hz
    isplitl
    · iintro Hx; iframe
    ipureintro; exact fun he => absurd he hp
  icases HH with ⟨Hx, Hback, %hax, Hz⟩
  wp_apply wp_divWVW z x zs xs dq (W64 0) y hr.1.symm hax hy $$ [$Hz $Hx]
    as %r ⟨%rs, -, Hx, %hv⟩
  ihave Hx := Hback $$ Hx
  iapply HΦ
  iframe
  ipureintro
  rw [show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.add_zero] at hv
  rw [hv.1, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by word) hv.2]

end proof

end Perennial
