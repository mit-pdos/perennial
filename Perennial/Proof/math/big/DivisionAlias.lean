/- Either destination of a division can supply either input. -/
module

public import Perennial.Proof.math.big.MagnitudeDivision

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def divisionAlias (d : Option DFrac) (z t x : GoSlice) (zs ts xs : List w64) : Prop :=
  d = none → (x = z ∧ xs = zs) ∨ (x = t ∧ xs = ts)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

private theorem borrow (z t x : GoSlice) (zs ts xs : List w64) (d : Option DFrac)
    (ha : divisionAlias d z t x zs ts xs) :
    (z ↦*{DFrac.own (1 : Qp).half} zs ∗ operand d x xs : IProp GF) ⊢
      ∃ e : Option DFrac, ⌜sameInput e t x ts xs⌝ ∗ operand e x xs ∗
        (operand e x xs -∗ z ↦*{DFrac.own (1 : Qp).half} zs ∗ operand d x xs) := by
  iintro ⟨Hz, Hx⟩
  cases d with
  | some dq =>
    iexists some dq
    isplitr
    · ipureintro; simp [sameInput]
    iframe Hx
    iintro Hx
    iframe
  | none =>
    rcases ha rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · iexists some (DFrac.own (1 : Qp).half)
      simp only [operand]
      isplitr
      · ipureintro; simp [sameInput]
      iframe Hz
      iintro Hz
      iframe
    iexists none
    isplitr
    · ipureintro; simp [sameInput]
    iframe Hx
    iintro Hx
    iframe

theorem division_frame (z t x y : GoSlice) (zs ts xs ys : List w64) (a b : Option DFrac)
    (ax : divisionAlias a z t x zs ts xs) (ay : divisionAlias b z t y zs ts ys) :
    DivisionFrame (GF := GF) (hG := hG)
      iprop(z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗
        operand a x xs ∗ operand b y ys)
      iprop(operand a x xs ∗ operand b y ys) z t x y xs ys := by
  constructor
  · iintro ⟨Hz, Hzc, Ht, Htc, Hx, Hy⟩
    icases (half_words z zs).1 $$ Hz with ⟨Hz, Hz'⟩
    icases (half_words t ts).1 $$ Ht with ⟨Ht, Ht'⟩
    icases borrow z t x zs ts xs a ax $$ [$Hz $Hx] with ⟨%dx, %hx, Hx, Hbx⟩
    icases borrow z t y zs ts ys b ay $$ [$Hz' $Hy] with ⟨%dy, %hy, Hy, Hby⟩
    icases read_operand t x ts xs dx hx $$ [$Ht $Hx] with ⟨Hx, Hrx⟩
    icases read_operand t y ts ys dy hy $$ [$Ht' $Hy] with ⟨Hy, Hry⟩
    iexists _, _
    iframe Hx Hy
    iintro Hx Hy
    icases Hrx $$ Hx with ⟨Ht, Hx⟩
    icases Hry $$ Hy with ⟨Ht', Hy⟩
    icases Hbx $$ Hx with ⟨Hz, Hx⟩
    icases Hby $$ Hy with ⟨Hz', Hy⟩
    ihave Hz := (half_words z zs).2 $$ [$Hz $Hz']
    ihave Ht := (half_words t ts).2 $$ [$Ht $Ht']
    iframe
  · iintro ⟨Hz, Hzc, Ht, Htc, Hx, Hy⟩
    icases (half_words t ts).1 $$ Ht with ⟨Ht, Ht'⟩
    icases borrow t z x ts zs xs a (fun h => (ax h).symm) $$ [$Ht $Hx] with ⟨%d, %hx, Hx, Hback⟩
    iexists zs, ts, d
    iframe Hz Hzc Hx
    isplitr
    · ipureintro; exact hx
    iintro Hx
    icases Hback $$ Hx with ⟨Ht, Hx⟩
    ihave Ht := (half_words t ts).2 $$ [$Ht $Ht']
    iframe
  iintro ⟨Hz, Hzc, Ht, Htc, Hx, Hy⟩
  icases (half_words z zs).1 $$ Hz with ⟨Hz, Hz'⟩
  icases borrow z t x zs ts xs a ax $$ [$Hz $Hx] with ⟨%dx, %hx, Hx, Hbx⟩
  icases borrow z t y zs ts ys b ay $$ [$Hz' $Hy] with ⟨%dy, %hy, Hy, Hby⟩
  iexists ts, dx, dy
  iframe Ht Htc Hx Hy
  isplitr
  · ipureintro; exact ⟨hx, hy⟩
  iintro Hx Hy
  icases Hbx $$ Hx with ⟨Hz, Hx⟩
  icases Hby $$ Hy with ⟨Hz', Hy⟩
  ihave Hz := (half_words z zs).2 $$ [$Hz $Hz']
  iframe Hx Hy
  iexists zs
  iframe

end Perennial.math.big
