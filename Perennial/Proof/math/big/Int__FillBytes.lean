/-
The proof of `math/big.Int.FillBytes`.
-/
module

public import Perennial.Spec.math.big.Int__FillBytes
public import Perennial.Spec.math.big.nat__bytes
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

theorem math.big.Int.FillBytes.wp_frac (dq : DFrac)
    (wp_bytes : math.big.nat.bytes.spec (GF := GF) (hG := hG)) :
    math.big.Int.FillBytes.fracSpec (GF := GF) (hG := hG) dq := fun p x b bs hf => by
  wp_start as ⟨Hp, Hb⟩
  unfold ownInt
  icases Hp with ⟨%a, %ws, Hp, Hs, Hc, %hx, %hn⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  have he : (x.natAbs : _root_.Int) = natValue ws := by
    have := natValue_nonneg ws
    split at hx <;> omega
  rw [he] at hf
  wp_auto
  wp_apply wp_slice_clear $$ Hb as Hb
  wp_method_call
  wp_auto
  rw [show zero_val w8 = W8 0 from rfl]
  wp_apply wp_bytes _ ws _ b bs.length hf $$ [$Hs $Hb] as %i ⟨%vs, Hs, Hb, %hv⟩
  ihave Hp := Hpc $$ Hpn Hpa
  iapply HΦ
  iexists vs
  iframe Hb
  isplitl
  · iexists a, ws
    iframe
    ipureintro
    exact ⟨hx, hn⟩
  ipureintro
  exact ⟨hv.1, hv.2.1.trans he.symm⟩

theorem math.big.Int.FillBytes.wp_proof
    (wp_bytes : math.big.nat.bytes.spec (GF := GF) (hG := hG)) :
    math.big.Int.FillBytes.spec (GF := GF) (hG := hG) :=
  math.big.Int.FillBytes.wp_frac (.own 1) wp_bytes

end proof

end Perennial
