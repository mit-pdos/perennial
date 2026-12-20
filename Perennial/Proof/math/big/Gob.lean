/-
Go's version-one gob encoding of signed integers.
-/
module

public import Perennial.Proof.math.big.Bytes

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std

/-- Version 1, sign in the low bit, then the shortest unsigned magnitude. -/
def gobEncoding (x : Int) (bs : List w8) : Prop :=
  ∃ mag : List w8, bs = (if x < 0 then W8 3 else W8 2) :: mag ∧
    byteValue mag = x.natAbs ∧ mag.head? ≠ some (W8 0)

/-- The decoder accepts leading zeros and the empty input. Only an
unsupported version returns an error. -/
def gobValue : List w8 → Option (Bool × Int)
  | [] => some (false, 0)
  | h :: bs => if h >>> W64 1 = W8 1 then some (!(decide (h &&& W8 1 = W8 0)), byteValue bs)
               else none

theorem gob_roundtrip (x : Int) (bs : List w8) (h : gobEncoding x bs) :
    gobValue bs = some (decide (x < 0), (x.natAbs : Int)) := by
  obtain ⟨mag, rfl, hv, _⟩ := h
  rw [gobValue, hv]
  by_cases hx : x < 0
  · rw [ite_eq_left hx, decide_eq_true hx]; rfl
  rw [ite_eq_right hx, decide_eq_false hx]; rfl

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- GobDecode sets the sign before decoding the magnitude. A negative
header with a zero magnitude leaves a noncanonical negative zero. -/
def ownGobValue (p : Loc) (neg : Bool) (mag : Int) : IProp GF :=
  if neg = true ∧ mag = 0 then
    iprop(∃ a : Int', p ↦ a ∗ a.abs' ↦* ([] : List w64) ∗
      ownSliceCap w64 a.abs' (DFrac.own 1) ∗ ⌜a.neg' = true⌝)
  else ownInt p (if neg then -mag else mag)

theorem ownGobValue_canonical (p : Loc) (x : Int) :
    (ownGobValue (GF := GF) p (decide (x < 0)) x.natAbs) = ownInt p x := by
  unfold ownGobValue
  rw [ite_eq_right (by simp; omega)]
  congr 1
  split <;> simp_all <;> omega

end Perennial.math.big
