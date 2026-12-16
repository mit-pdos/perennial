/-
The proof of `math/big.Int.Bytes`.
-/
module

public import Perennial.Spec.math.big.Int__Bytes
public import Perennial.Spec.math.big.nat__bytes
public import Perennial.Proof.math.big.Encode
public import Perennial.Proof.math.big.WordBounds
public import Perennial.Proof.math.big.Fractional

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

theorem math.big.Int.Bytes.wp_frac (dq : DFrac)
    (wp_bytes : math.big.nat.bytes.spec (GF := GF) (hG := hG)) :
    math.big.Int.Bytes.fracSpec (GF := GF) (hG := hG) dq := fun p x => by
  wp_start as Hp
  unfold ownInt
  icases Hp with ⟨%a, %ws, Hp, Hs, Hc, %hx, %hn⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  have he : (x.natAbs : _root_.Int) = natValue ws := by
    have := natValue_nonneg ws
    split at hx <;> omega
  ihave %hs := ownSlice_len $$ Hs
  ihave %hb := words_bound $$ Hs
  unfold maxAddr at hb
  wp_auto
  have hl : sint.nat (a.abs'.len * W64 8) = 8 * ws.length := by rw [hs.1]; word
  wp_apply wp_slice_make2 (V := w8) (a.abs'.len * W64 8) as %b ⟨Hb, Hbc⟩
  · ipureintro; word
  wp_method_call
  wp_auto
  rw [hl, show zero_val w8 = W8 0 from rfl]
  wp_apply wp_bytes _ ws _ b _ (fits_words ws) $$ [$Hs $Hb] as %i ⟨%bs, Hs, Hb, %hv⟩
  obtain ⟨_, hv, hi, hib, hz, hfirst⟩ := hv
  ihave %lb := ownSlice_len $$ Hb
  ihave %wb := ownSlice_wf $$ Hb
  rw [ite_eq_left (by word)]
  wp_auto
  icases ownSlice_slice_with_cap i b.len b bs ⟨hi, hib, by omega⟩ $$ [$Hb $Hbc]
    with ⟨-, Hb, Hbc⟩
  rw [subslice, ← lb.1, List.take_length]
  ihave Hp := Hpc $$ Hpn Hpa
  iapply HΦ
  iexists bs.drop (sint.nat i)
  iframe Hb Hbc
  isplitl
  · iexists a, ws
    iframe
    ipureintro
    exact ⟨hx, hn⟩
  ipureintro
  rw [trim_zeros _ _ hz, hv, he, List.head?_drop]
  exact ⟨rfl, hfirst⟩

theorem math.big.Int.Bytes.wp_proof
    (wp_bytes : math.big.nat.bytes.spec (GF := GF) (hG := hG)) :
    math.big.Int.Bytes.spec (GF := GF) (hG := hG) :=
  math.big.Int.Bytes.wp_frac (.own 1) wp_bytes

end proof

end Perennial
