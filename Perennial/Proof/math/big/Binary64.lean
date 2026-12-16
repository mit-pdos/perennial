/- The rounding data and temporary floats used by Int.Float64. -/
module

public import Perennial.Proof.math.big.IntegerMantissa

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

/-- The three inputs for nearest-even rounding, before Go shortens the slice. -/
structure RoundingBits where
  high : w64
  guard : w64
  sticky : w64

def roundingBits (ws : List w64) : RoundingBits :=
  let k := 64*ws.length-54
  ⟨wordAt ws (ws.length-1), W64 (bitAt (natValue ws) k),
    if natValue ws % 2^k = 0 then W64 0 else W64 1⟩

def RoundingBits.up (b : RoundingBits) : Bool :=
  decide (b.guard ≠ W64 0 ∧ (b.sticky ≠ W64 0 ∨ b.high &&& W64 2048 ≠ W64 0))

def RoundingBits.accuracy (b : RoundingBits) (neg : Bool) : w8 :=
  if b.guard ||| b.sticky = W64 0 then W8 0 else if b.up != neg then W8 1 else W8 (-1)

def RoundingBits.carry (b : RoundingBits) : Bool :=
  decide (b.up ∧ 2^64 ≤ b.high.toNat + 2048)

def RoundingBits.word (b : RoundingBits) : w64 :=
  if b.carry then W64 (2^63)
  else (if b.up then b.high + W64 2048 else b.high) &&& ~~~(W64 2047)

def roundedFloat (z : Loc) (b : RoundingBits) (e : w32) (neg : Bool) : IProp GF :=
  iprop(∃ a : Float, z ↦ a ∗ ⌜a.neg' = neg ∧ a.acc' = b.accuracy neg⌝ ∗
    if b.carry ∧ e = W32 (2^31-1) then ⌜a.form' = W8 2⌝ else
      a.mant' ↦* [b.word] ∗ ⌜a.form' = W8 1 ∧ a.exp' = if b.carry then e+W32 1 else e⌝)

def binary64Target : Float :=
  Float.mk (W32 53) (W8 0) (W8 0) (W8 0) false slice.nil (W32 0)

def exactFloat (z : Loc) (x : Int) : IProp GF :=
  iprop(∃ (a : Float) (ws : List w64), z ↦ a ∗ a.mant' ↦* ws ∗
    ownSliceCap w64 a.mant' (DFrac.own 1) ∗
    ⌜IntegerMantissa x.natAbs ws ∧ a.neg' = decide (x < 0) ∧ a.form' = W8 1 ∧
      a.mode' = W8 0 ∧ a.acc' = W8 0 ∧ a.prec'.toNat = Nat.max (x.natAbs.log2+1) 64 ∧
      a.exp'.toNat = x.natAbs.log2+1⌝)

def packedExponent (b : RoundingBits) (n : Nat) : Nat := n-1 + b.carry.toNat

def packedFloat (b : RoundingBits) (n : Nat) (neg : Bool) : w64 × w8 :=
  let e := packedExponent b n
  if 1023 < e then
    if neg then (W64 0xfff0000000000000,W8 (-1)) else (W64 0x7ff0000000000000,W8 1)
  else
    let sign := if neg then W64 (2^63) else W64 0
    let exponent := W64 (e+1023) <<< W64 52
    let significand := (b.word >>> W64 11) &&& W64 (2^52-1)
    (sign ||| exponent ||| significand,b.accuracy neg)

end Perennial.math.big
