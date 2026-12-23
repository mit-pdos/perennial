/-
Shared definitions of the proofs of `internal/strconv`'s shortest formatting of a `float64`
(`ftoa.go`, `ftoadbox.go`): the exponents of the Dragonbox algorithm, the digits a `decimalSlice`
holds, and a slice appended to.
-/
module

public import Perennial.Proof.internal.strconv.Base

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace internal.strconv

/-- `mulLog10_2(e)`, `⌊e * log10 2⌋` for the exponents used. -/
def log10_2 (e : w64) : w64 := BitVec.sshiftRight' (e * W64 78913) (W64 18)
/-- `mulLog10_2MinusLog10_4Over3(e)`, `⌊e * log10 2 - log10 (4/3)⌋` for the exponents used. -/
def log10_2m (e : w64) : w64 := BitVec.sshiftRight' (e * W64 631305 - W64 261663) (W64 21)
/-- `mulLog2_10(k)`, `⌊k * log2 10⌋` for the exponents used. -/
def log2_10 (k : w64) : w64 := BitVec.sshiftRight' (k * W64 108853) (W64 15)
/-- `dboxPow64`'s second result, the shift `β` for the power `10^k` and the exponent `e`. -/
def betaOf (k e : w64) : w64 := e + (W64 1 + log2_10 k) - W64 1
/-- The binary exponent of the `n`-th finite `float64` exponent, from `-1074` (`n < 2046`). -/
def expOf (n : Nat) : w64 := W64 ((n : Int) - 1074)
/-- `k` is an exponent of `pow10Tab`. -/
def powOk (k : w64) : Prop := -348 ≤ sint.Z k ∧ sint.Z k ≤ 347
/-- A shift `β` the `dbox` functions take. -/
def betaOk (β : w64) : Prop := 0 ≤ sint.Z β ∧ sint.Z β ≤ 9
instance (k : w64) : Decidable (powOk k) := by unfold powOk; infer_instance
instance (β : w64) : Decidable (betaOk β) := by unfold betaOk; infer_instance

set_option maxRecDepth 100000 in
/-- For the exponent of every finite `float64`, both powers `dboxFtoa64` asks for (of a mantissa
other than `2^52`, or of `2^52`) are in the table, and their shifts are between 0 and 9. -/
theorem beta_all : ∀ n < 2046,
    powOk (W64 2 + -log10_2 (expOf n)) ∧ powOk (-log10_2m (expOf n)) ∧
      betaOk (betaOf (W64 2 + -log10_2 (expOf n)) (expOf n)) ∧
      betaOk (betaOf (-log10_2m (expOf n)) (expOf n)) := by
  decide +kernel

section wps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.strconv.Assumptions]

/-- The digits of the `decimalSlice` `dv`: its slice is owned, and `nd` is its length. -/
def ownDigits (dv : decimalSlice) : IProp GF :=
  iprop(∃ ds : List w8, dv.d' ↦* ds ∗ ⌜sint.Z dv.nd' = ds.length⌝)

/-- `dst'` is `dst` (holding `bs`) with some bytes after it, owned with its capacity; `dst` can be
recovered from it (as `wp_slice_append_undo`). -/
def appendedTo (dst : GoSlice) (bs : List w8) (dst' : GoSlice) : IProp GF :=
  iprop(∃ q : List w8, dst' ↦* (bs ++ q) ∗ ownSliceCap w8 dst' (DFrac.own 1) ∗
    (dst' ↦* (bs ++ q) ∗ ownSliceCap w8 dst' (DFrac.own 1) -∗
      dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1)))

theorem appendedTo_refl (dst : GoSlice) (bs : List w8) :
    dst ↦* bs ∗ ownSliceCap w8 dst (DFrac.own 1) ⊢ appendedTo (GF := GF) dst bs dst := by
  unfold appendedTo
  iintro ⟨Hd, Hcap⟩
  iexists []
  rw [List.append_nil]
  iframe
  iintro H
  iexact H

/-- An `append` to a slice appended to. -/
theorem wp_append_appendedTo (dst : GoSlice) (bs : List w8) (d sl : GoSlice) (vs : List w8)
    (dq : DFrac) :
    {{ (appendedTo dst bs d ∗ sl ↦*{dq} vs : IProp GF) }}
      (App (App (Val #(functions go.append [go.SliceType go.byte])) (Val #d)) (Val #sl))
    {{ (d' : GoSlice), RET #d'; appendedTo dst bs d' ∗ sl ↦*{dq} vs }} := by
  wp_start_folded as ⟨H, Hsl⟩
  unfold appendedTo
  icases H with ⟨%q, Hd, Hcap, Hundo⟩
  wp_apply wp_slice_append_undo (V := w8) _ _ _ _ _ $$ [$Hd $Hcap $Hsl]
      as %d' ⟨Hd, Hcap, Hsl, Hundo'⟩
  iapply HΦ
  iframe Hsl
  iexists _
  rw [List.append_assoc]
  iframe Hd Hcap
  iintro H
  iapply Hundo
  iapply Hundo' $$ H

end wps

end internal.strconv

end Perennial
