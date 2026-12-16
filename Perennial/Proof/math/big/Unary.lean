/-
Ownership for unary operations that may overwrite the input.
-/
module

public import Perennial.Proof.math.big.Operand

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- After the input struct has been read, make the receiver writable and
return a continuation for reassembling a separate source. -/
theorem math.big.open_unary (p q : Loc) (z x : _root_.Int) (b : math.big.Int') (xs : List w64)
    (hx : x = if b.neg' then -natValue xs else natValue xs)
    (nx : natNormalized xs) (zx : xs = [] → b.neg' = false) :
    (q ↦ b ∗ b.abs' ↦* xs ∗ ownSliceCap w64 b.abs' (DFrac.own 1) ∗
      (if p = q then iprop(True) else ownInt p z) : IProp GF) ⊢
    ∃ (a : Int') (ws : List w64) (d : Option DFrac),
        p ↦ a ∗ a.abs' ↦* ws ∗ ownSliceCap w64 a.abs' (DFrac.own 1) ∗
        operand d b.abs' xs ∗ ⌜sameInput d a.abs' b.abs' ws xs⌝ ∗
        (operand d b.abs' xs -∗ (if p = q then iprop(True) else ownInt q x)) := by
  iintro ⟨Hq, Hxs, Hxc, Hp⟩
  unfold ownInt
  by_cases he : p = q
  · subst p
    simp only [↓reduceIte]
    iexists b, xs, none
    simp only [operand]
    iframe
    isplitr
    · ipureintro; simp [sameInput]
    iintro _; ipureintro; trivial
  simp only [ite_eq_right he]
  icases Hp with ⟨%a, %ws, Hp, Hws, Hwc, -⟩
  iexists a, ws, some (DFrac.own 1)
  simp only [operand]
  iframe Hp Hws Hwc Hxs
  isplitr
  · ipureintro; simp [sameInput]
  iintro Hxs
  iexists b, xs
  iframe
  ipureintro
  exact ⟨hx, nx, zx⟩

end proof

end Perennial
