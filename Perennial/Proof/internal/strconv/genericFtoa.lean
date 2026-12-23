/-
The proof of `internal.strconv.genericFtoa`.
-/
module

public import Perennial.Spec.internal.strconv.genericFtoa
public import Perennial.Spec.internal.strconv.float64bits
public import Perennial.Spec.internal.strconv.formatDigits
public import Perennial.Spec.internal.strconv.dboxFtoa
public import Perennial.Golang.Theory.MinMax
public import Perennial.Golang.Theory.Plain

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

theorem internal.strconv.genericFtoa.wp_proof
    (wp_float64bits : internal.strconv.float64bits.spec (GF := GF) (hG := hG))
    (wp_formatDigits : internal.strconv.formatDigits.spec (GF := GF) (hG := hG))
    (wp_dboxFtoa : internal.strconv.dboxFtoa.spec (GF := GF) (hG := hG)) :
    internal.strconv.genericFtoa.spec (GF := GF) (hG := hG) := by
  intro dst bs x
  wp_start as ⟨Hb, Hcap⟩
  wp_auto
  wp_apply wp_float64bits
  ihave #Hinit := internal.strconv.isInit_access $$ Hpkg
  iunfold internal.strconv.isInit at Hinit
  icases Hinit with ⟨#Ho, #Hf, -⟩
  iStructNamed Hf
  ipersist mantbits
  ipersist expbits
  ipersist bias
  wp_auto
  -- the exponent's field, 11 bits
  have hE : ∀ y : w64, 0 ≤ sint.Z (y >>> W64 52 &&& W64 1 <<< W64 11 - W64 1) ∧
      sint.Z (y >>> W64 52 &&& W64 1 <<< W64 11 - W64 1) ≤ 2047 := by
    intro y
    have h : (y >>> W64 52 &&& W64 1 <<< W64 11 - W64 1).toNat ≤ 2047 := by
      rw [BitVec.toNat_and]; exact Nat.and_le_right
    word
  specialize hE x
  rw [show W64 1 <<< W64 11 - W64 1 = W64 2047 from by decide] at *
  generalize x >>> W64 52 &&& W64 2047 = E at *
  generalize (x &&& W64 1 <<< W64 52 - W64 1) = M at *
  generalize (!decide (x >>> (W64 11 + W64 52) = W64 0)) = neg
  wp_if_destruct
  · -- an infinity or NaN
    ihave Hb := appendedTo_refl dst bs $$ [$Hb $Hcap]
    repeat' first | wp_if_destruct | wp_auto
    all_goals
      wp_apply wp_string_to_bytes as %sl ⟨Hsl, -⟩
      wp_apply wp_append_appendedTo dst bs $$ [$Hb $Hsl] as %d' ⟨Hb, -⟩
      iapply HΦ
      iexact Hb
  -- a finite number, of exponent `expOf n`
  wp_join iprop(∃ (n : Nat) (m : w64) (dn : Bool),
      "exp" ∷ exp_ptr ↦ (expOf n + W64 52 - W64 (-1023)) ∗ "mant" ∷ mant_ptr ↦ m ∗
      "denorm" ∷ denorm_ptr ↦ dn ∗ "%Hn" ∷ ⌜n < 2046⌝ ∗ "flt" ∷ flt_ptr ↦ globalAddr float64info)
    with [exp mant denorm flt] as ⟨%n, %m, %dn, exp, mant, denorm, %Hn, flt⟩
  · iexists 0, _, _
    iframe
    ipureintro; decide
  · iexists (sint.nat E - 1), _, _
    have h1 : sint.Z E ≠ 2047 := fun h => Hif (by word)
    have h2 : E = expOf (sint.nat E - 1) + W64 52 - W64 (-1023) := by unfold expOf; word
    rw [← h2]
    iframe
    ipureintro; word
  wp_if_destruct
  · -- zero: no digits
    wp_apply wp_formatDigits $$ [$Hb $Hcap] as %d' H
    · unfold internal.strconv.ownDigits
      iexists []
      isplitl
      · iapply ownSlice_nil
      ipureintro; rfl
    iapply HΦ
    iexact H
  · have hz : (zero_val (GoArray w8 32)).arr.length = 32 := rfl
    rw [show expOf n + W64 52 - W64 (-1023) + W64 (-1023) - W64 52 = expOf n by word]
    ihave Hsl := slice_array (GF := GF) buf_ptr _ _ (by decide) $$ buf
    wp_apply wp_dboxFtoa digs_ptr _ (zero_val (GoArray w8 32)).arr m n dn (by rw [hz]; decide) Hn
      $$ [digs Hsl] as H
    · iframe digs
      simp only [show sint.Z (W64 0) = 0 from rfl, go.arrayIndexRef_0,
        show W64 32 - W64 0 = W64 32 from rfl]
      iexact Hsl
    icases H with ⟨%dv, digs, Hd⟩
    wp_auto
    wp_apply wp_max_int
    wp_apply wp_formatDigits $$ [$Hb $Hcap $Hd] as %d' H
    iapply HΦ
    iexact H

end proof

end Perennial
