/- Lend a stack to nested multiplication while its caller keeps live scratch slices. -/
module

public import Perennial.Proof.math.big.ProductAlias
public import Perennial.Proof.math.big.Backing

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def lendStack (p : Loc) (R : IProp GF) (P : GoSlice → IProp GF → Prop) : Prop :=
  R ⊢ ∃ (b : GoSlice) (F : IProp GF), stackTop p b ∗ F ∗ ⌜P b F⌝ ∗
    (stackAfter p b -∗ F -∗ R)

theorem lendStack.owned (p : Loc) (n : w64) (P : GoSlice → IProp GF → Prop)
    (h : ∀ (s : GoSlice) (ws : List w64), P s iprop(s ↦* ws)) :
    lendStack p (ownStack p n) P := by
  unfold lendStack
  iintro H; iunfold ownStack at H
  icases H with ⟨%s, %ws, Hp, Hs, Hc, %he⟩
  iexists s.w', iprop(s.w' ↦* ws)
  unfold stackTop
  iframe
  isplitr
  · ipureintro; apply h
  iintro Hp Hs
  iapply stackAfter.close p s.w' ws n he $$ [$Hp $Hs]

theorem lendStack.after (p : Loc) (b : GoSlice) (G : IProp GF) (P : GoSlice → IProp GF → Prop)
    (loan : lendStack p (ownStack p b.len) P) (hg : P b G) :
    lendStack p (iprop(stackAfter p b ∗ G)) P := by
  unfold lendStack
  iintro ⟨Hp, HG⟩
  iunfold stackAfter at Hp
  icases Hp with (Hp | Hp)
  · iexists b, G
    iframe
    isplitr
    · ipureintro; exact hg
    iintro Hp HG
    unfold stackAfter
    iframe
  unfold lendStack at loan
  icases loan $$ Hp with ⟨%s, %F, Hp, HF, %hf, Hclose⟩
  iexists s, F
  iframe Hp HF
  isplitr
  · ipureintro; exact hf
  iintro Hp HF
  iframe HG
  unfold stackAfter
  iright; iapply Hclose $$ Hp HF

def squareLoan (p : Loc) (R : IProp GF) (s x : GoSlice) (xs : List w64) (d : Option DFrac) : Prop :=
  ∀ (recv t : GoSlice), (d ≠ none → recv = s) →
    lendStack p R fun b F => SquareFrame b
      (iprop(F ∗ backing recv t ∗ ownSliceCap w64 t (DFrac.own 1) ∗ ownSliceCap w64 x (d.getD (DFrac.own 1))))
      t x xs (d.getD (DFrac.own 1))

theorem squareLoan.owned (p : Loc) (n : w64) (s x : GoSlice) (xs : List w64) (d : Option DFrac) :
    squareLoan (GF := GF) p (ownStack p n) s x xs d := by
  intro recv t _
  apply lendStack.owned
  intro b ws
  constructor
  · intro ts
    unfold covers
    iintro ⟨⟨Hb, Hback, Htc, Hxc⟩, Ht, Hx⟩
    iexists ws; iframe Hb
    iintro Hb; iframe
  intro z zs ts hz
  iintro ⟨Hz, ⟨-, -, Htc, -⟩, Ht, -⟩
  iapply apart_scratch z t zs ts _ hz $$ [$Hz $Ht $Htc]

theorem square_return (s x recv t r : GoSlice) (ws xs : List w64) (d : Option DFrac)
    (ha : sameInput d s x ws xs) (he : d ≠ none → recv = s)
    (hr : r = slice.slice t w64 (W64 0) r.len) :
    (backing recv t ∗ x ↦*{d.getD (DFrac.own 1)} xs ∗ ownSliceCap w64 x (d.getD (DFrac.own 1)) :
      IProp GF) ⊢ backing s r ∗ productOperand d x xs := by
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    simp only [Option.getD, productOperand]
    iintro ⟨-, Hx, Hxc⟩
    isplitl [Hx Hxc]
    · unfold backing; iright; iexists xs; iframe
    ipureintro; trivial
  | some dq =>
    rw [he (by simp)]
    simp only [Option.getD, productOperand]
    iintro ⟨Hb, Hx, Hxc⟩
    iframe Hx Hxc
    unfold backing
    icases Hb with (%ht | Hs)
    · ileft; ipureintro
      exact hr.trans (by rw [ht, slice_slice_zero _ _ _ _ (by decide)])
    iright; iexact Hs

def productLoan (p : Loc) (R : IProp GF) (s x y : GoSlice) (xs ys : List w64)
    (a c : Option DFrac) : Prop :=
  ∀ (recv t : GoSlice) (dx dy : DFrac),
    (a ≠ none → c ≠ none → recv = s ∧ dx = a.getD (DFrac.own 1) ∧ dy = c.getD (DFrac.own 1)) →
    lendStack p R fun b F => ProductFrame b
      (iprop(F ∗ backing recv t ∗ ownSliceCap w64 t (DFrac.own 1) ∗
        ownSliceCap w64 x dx ∗ ownSliceCap w64 y dy)) t x y xs ys dx dy

theorem productLoan.owned (p : Loc) (n : w64) (s x y : GoSlice) (xs ys : List w64)
    (a c : Option DFrac) :
    productLoan (GF := GF) p (ownStack p n) s x y xs ys a c := by
  intro recv t dx dy _
  apply lendStack.owned
  intro b ws
  constructor
  · intro ts
    unfold covers
    iintro ⟨⟨Hb, Hback, Htc, Hxc, Hyc⟩, Ht, Hx, Hy⟩
    iexists ws; iframe Hb
    iintro Hb; iframe
  intro z zs ts hz
  iintro ⟨Hz, ⟨-, -, Htc, Hxc, Hyc⟩, Ht, Hx, Hy⟩
  ihave %ax := apart_scratch z x zs xs dx hz $$ [$Hz $Hx $Hxc]
  ihave %ay := apart_scratch z y zs ys dy hz $$ [$Hz $Hy $Hyc]
  ihave %at' := apart_scratch z t zs ts _ hz $$ [$Hz $Ht $Htc]
  ipureintro
  exact ⟨ax, ay, at'⟩

theorem backing.finish (s recv z r : GoSlice)
    (hw : 0 ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap)
    (hr : r = slice.slice z w64 (W64 0) r.len) :
    (backing s recv ∗ backing recv z : IProp GF) ⊢ backing s r := by
  iintro H
  ihave Hb := backing.trans s recv z hw $$ H
  unfold backing
  icases Hb with (%ht | Hs)
  · ileft; ipureintro
    exact hr.trans (by rw [ht, slice_slice_zero _ _ _ _ (by decide)])
  iright; iexact Hs

end Perennial.math.big
