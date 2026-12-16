/- Alias tests for magnitudes with spare capacity. -/
module

public import Perennial.Proof.math.big.ProductInputs
public import Perennial.Proof.math.big.Backing
public import Perennial.Proof.math.big.ProductFrame
public import Perennial.Proof.math.big.FixedSquare

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Even read-only fractions can account for the last address of a slice. -/
theorem full_words (x : GoSlice) (xs : List w64) (dq : DFrac) :
    (x ↦*{dq} xs ∗ ownSliceCap w64 x dq : IProp GF) ⊢
      ∃ ws : List w64, slice.slice x w64 (W64 0) x.cap ↦*{dq} ws := by
  iintro ⟨Hx, Hc⟩
  by_cases he : x.len = x.cap
  · rw [← he, ← slice_slice_trivial (V := w64)]
    iexists xs; iframe
  ihave %lx := ownSlice_len $$ Hx
  ihave %hwf := ownSlice_wf $$ Hx
  rw [ownSliceCap_unseal]
  unfold ownSliceCapDef
  rw [show sint.Z x.cap - sint.Z x.len = sint.Z (x.cap - x.len) by word]
  icases Hc with (%hc | ⟨%hw, %a, Ha⟩)
  · exact absurd hc.2.2 he
  obtain ⟨ws⟩ := a
  ihave Htail : (slice.slice x w64 x.len x.cap ↦*{dq} ws : IProp GF) $$ [Ha]
  · rw [ownSlice_unseal]
    unfold ownSliceDef
    iright
    simp only [slice.slice]
    iframe
    ipureintro; omega
  iexists xs ++ ws
  iapply ownSlice_combine x.len x dq xs ws (W64 0) x.cap
    ⟨by rw [lx.1]; word, by decide, by word, hw.2⟩ $$ [Hx] Htail
  iapply (ownSlice_trivial_slice x dq xs).1 $$ Hx

theorem apart_owned (z x : GoSlice) (zs xs : List w64) (dq : DFrac) :
    (z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ x ↦*{dq} xs ∗ ownSliceCap w64 x dq : IProp GF) ⊢
      ⌜apart (GF := GF) (hG := hG) z x⌝ := by
  iintro ⟨Hz, Hzc, Hx, Hxc⟩
  icases full_words z zs _ $$ [$Hz $Hzc] with ⟨%ws, Hz⟩
  icases full_words x xs _ $$ [$Hx $Hxc] with ⟨%vs, Hx⟩
  have full (s : GoSlice) : (slice.slice s w64 (W64 0) s.cap).cap =
      (slice.slice s w64 (W64 0) s.cap).len := by rw [(slice_prefix_len _ _).1, (slice_prefix_len _ _).2]
  ihave %ha := apart_prefix _ _ ws vs dq x.len (full z) (full x) $$ [$Hz $Hx]
  rw [slice_slice_zero _ _ _ _ (by decide), ← slice_slice_trivial (V := w64)] at ha
  ipureintro
  simpa only [apart, sliceIndexRef, slice.slice, show sint.Z (W64 0) = 0 from rfl,
    go.arrayIndexRef_0, show z.cap - W64 0 = z.cap by word] using ha

theorem apart_scratch (t x : GoSlice) (ts xs : List w64) (dq : DFrac) (ht : t.cap = t.len) :
    (t ↦* ts ∗ x ↦*{dq} xs ∗ ownSliceCap w64 x dq : IProp GF) ⊢
      ⌜apart (GF := GF) (hG := hG) t x⌝ := by
  iintro ⟨Ht, Hx, Hc⟩
  ihave %lt := ownSlice_len $$ Ht
  iapply apart_owned t x ts xs dq $$ [$Ht $Hx $Hc]
  iapply ownSliceCap_empty t ht.symm lt.2



/-- The caller owns a complete stack, so the active prefix is available
even while the output contents change. -/
theorem product_frame (s z x y : GoSlice) (ws xs ys : List w64) (dx dy : DFrac) :
    ProductFrame (GF := GF) s
      (iprop(s ↦* ws ∗ ownSliceCap w64 z (DFrac.own 1) ∗ ownSliceCap w64 x dx ∗ ownSliceCap w64 y dy))
      z x y xs ys dx dy := by
  constructor
  · intro zs
    unfold covers
    iintro ⟨⟨Hs, Hzc, Hxc, Hyc⟩, Hz, Hx, Hy⟩
    iexists ws; iframe Hs
    iintro Hs; iframe
  intro t ts zs ht
  iintro ⟨Ht, ⟨-, Hzc, Hxc, Hyc⟩, Hz, Hx, Hy⟩
  ihave %ax := apart_scratch t x ts xs dx ht $$ [$Ht $Hx $Hxc]
  ihave %ay := apart_scratch t y ts ys dy ht $$ [$Ht $Hy $Hyc]
  ihave %az := apart_scratch t z ts zs _ ht $$ [$Ht $Hz $Hzc]
  ipureintro
  exact ⟨ax, ay, az⟩

theorem square_frame (s z x : GoSlice) (ws xs : List w64) (dx : DFrac) :
    SquareFrame (GF := GF) s
      (iprop(s ↦* ws ∗ ownSliceCap w64 z (DFrac.own 1) ∗ ownSliceCap w64 x dx))
      z x xs dx := by
  constructor
  · intro zs
    unfold covers
    iintro ⟨⟨Hs, Hzc, Hxc⟩, Hz, Hx⟩
    iexists ws; iframe Hs
    iintro Hs; iframe
  intro t ts zs ht
  iintro ⟨Ht, ⟨-, Hzc, -⟩, Hz, -⟩
  iapply apart_scratch t z ts zs _ ht $$ [$Ht $Hz $Hzc]

theorem stackAfter.close (p : Loc) (s : GoSlice) (ws : List w64) (n : w64)
    (hn : s.len = n) :
    (stackAfter p s ∗ s ↦* ws : IProp GF) ⊢ ownStack p n := by
  subst n
  unfold stackAfter stackTop
  iintro ⟨(⟨Hp, Hc⟩ | Hp), Hs⟩
  · unfold ownStack
    iexists stack.mk s, ws
    iframe
    ipureintro; rfl
  iexact Hp


theorem productOperand.words (d : Option DFrac) (x : GoSlice) (xs : List w64) :
    productOperand (GF := GF) d x xs ⊢ operand d x xs ∗
      (operand d x xs -∗ productOperand d x xs) := by
  cases d with
  | none =>
    simp only [productOperand, operand]
    iintro H; iframe
    iintro H; iframe
  | some dq =>
    simp only [productOperand, operand]
    iintro ⟨Hx, Hc⟩
    iframe Hx
    iintro Hx; iframe

theorem productOperand.info (z x : GoSlice) (zs xs : List w64) (d : Option DFrac)
    (ha : sameInput d z x zs xs) :
    (z ↦* zs ∗ productOperand d x xs : IProp GF) ⊢
      ⌜(xs.length : Int) = sint.Z x.len ∧ sint.Z x.len ≤ sint.Z x.cap ∧
        8 * sint.Z x.len ≤ maxAddr⌝ := by
  iintro ⟨Hz, Hx⟩
  icases productOperand.words d x xs $$ Hx with ⟨Hx, -⟩
  iapply operand_info z x zs xs d ha $$ [$Hz $Hx]

theorem productOperand.restore (d : Option DFrac) (x : GoSlice) (xs : List w64) :
    (x ↦*{d.getD (DFrac.own 1)} xs ∗ ownSliceCap w64 x (d.getD (DFrac.own 1)) : IProp GF) ⊢
      productOperand d x xs := by
  cases d with
  | none => unfold productOperand; iintro _; ipureintro; trivial
  | some dq => exact .rfl

open Classical in
/-- The alias check switches to a nil destination if the receiver
is the input. With distinct owned buffers the check must fail. -/
theorem square_destination (z x : GoSlice) (zs xs : List w64) (d : Option DFrac)
    (ha : sameInput d z x zs xs) (hp : 0 < sint.Z x.cap) (recv : GoSlice)
    (he : recv = if apart (GF := GF) (hG := hG) z x then z else slice.nil) :
    (z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand d x xs : IProp GF) ⊢
      ∃ ws : List w64, ⌜d ≠ none → recv = z⌝ ∗ recv ↦* ws ∗ ownSliceCap w64 recv (DFrac.own 1) ∗
        x ↦*{d.getD (DFrac.own 1)} xs ∗ ownSliceCap w64 x (d.getD (DFrac.own 1)) := by
  cases d with
  | none =>
    obtain ⟨rfl, rfl⟩ := ha rfl
    rw [ite_eq_right (show ¬ apart (GF := GF) (hG := hG) x x from
      fun h => h ⟨hp, hp, rfl⟩)] at he
    subst recv
    simp only [Option.getD]
    iintro ⟨Hz, Hc, -⟩
    iexists []
    isplitr
    · ipureintro; simp
    iframe Hz Hc
    isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  | some dq =>
    simp only [productOperand, Option.getD]
    iintro ⟨Hz, Hc, Hx, Hxc⟩
    ihave %ax := apart_owned z x zs xs dq $$ [$Hz $Hc $Hx $Hxc]
    rw [ite_eq_left ax] at he
    subst recv
    iexists zs
    isplitr
    · ipureintro; simp
    iframe


open Classical in
theorem product_destination (z x y : GoSlice) (zs xs ys : List w64) (dx dy : Option DFrac)
    (ax : sameInput dx z x zs xs) (ay : sameInput dy z y zs ys)
    (px : 0 < sint.Z x.cap) (py : 0 < sint.Z y.cap) (recv : GoSlice)
    (he : recv = if apart (GF := GF) (hG := hG) z x ∧ apart (GF := GF) (hG := hG) z y
      then z else slice.nil) :
    (z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ productOperand dx x xs ∗ productOperand dy y ys :
       IProp GF) ⊢
      ∃ (ws : List w64) (qx qy : DFrac),
        ⌜dx ≠ none → dy ≠ none → recv = z ∧ qx = dx.getD (DFrac.own 1) ∧ qy = dy.getD (DFrac.own 1)⌝ ∗
        recv ↦* ws ∗ ownSliceCap w64 recv (DFrac.own 1) ∗
        x ↦*{qx} xs ∗ ownSliceCap w64 x qx ∗ y ↦*{qy} ys ∗ ownSliceCap w64 y qy ∗
        (x ↦*{qx} xs -∗ ownSliceCap w64 x qx -∗ y ↦*{qy} ys -∗ ownSliceCap w64 y qy -∗
          backing z recv ∗ productOperand dx x xs ∗ productOperand dy y ys) := by
  cases dx <;> cases dy
  case some.some d e =>
    simp only [productOperand]
    iintro ⟨Hz, Hc, ⟨Hx, Hxc⟩, Hy, Hyc⟩
    ihave %hx := apart_owned z x zs xs d $$ [$Hz $Hc $Hx $Hxc]
    ihave %hy := apart_owned z y zs ys e $$ [$Hz $Hc $Hy $Hyc]
    rw [ite_eq_left ⟨hx, hy⟩] at he
    subst recv
    iexists zs, d, e
    isplitr
    · ipureintro; simp
    iframe
    iintro Hx Hxc Hy Hyc; iframe
    unfold backing; ileft; ipureintro; exact slice_slice_trivial (V := w64) _
  case none.some e =>
    obtain ⟨rfl, rfl⟩ := ax rfl
    rw [ite_eq_right (by intro h; exact h.1 ⟨px, px, rfl⟩)] at he
    subst recv
    simp only [productOperand]
    iintro ⟨Hx, Hxc, -, Hy, Hyc⟩
    iexists [], DFrac.own 1, e
    isplitr
    · ipureintro; simp
    iframe Hx Hxc Hy Hyc
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    iintro Hx Hxc Hy Hyc; iframe Hy Hyc
    unfold backing; iright; iexists xs; iframe
  case some.none d =>
    obtain ⟨rfl, rfl⟩ := ay rfl
    rw [ite_eq_right (by intro h; exact h.2 ⟨py, py, rfl⟩)] at he
    subst recv
    simp only [productOperand]
    iintro ⟨Hy, Hyc, ⟨Hx, Hxc⟩, -⟩
    iexists [], d, DFrac.own 1
    isplitr
    · ipureintro; simp
    iframe Hx Hxc Hy Hyc
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    iintro Hx Hxc Hy Hyc; iframe Hx Hxc
    unfold backing; iright; iexists ys; iframe
  case none.none =>
    obtain ⟨rfl, rfl⟩ := ax rfl
    obtain ⟨rfl, rfl⟩ := ay rfl
    rw [ite_eq_right (by intro h; exact h.1 ⟨px, px, rfl⟩)] at he
    subst recv
    simp only [productOperand]
    iintro ⟨Hz, Hc, -, -⟩
    rw [dfrac_own_half_half 1]
    icases ((ownSlice_dfractional _ _).dfractional _ _).1 $$ Hz with ⟨Hx, Hy⟩
    icases ((ownSliceCap_dfractional _).dfractional _ _).1 $$ Hc with ⟨Hxc, Hyc⟩
    iexists [], DFrac.own (1 : Qp).half, DFrac.own (1 : Qp).half
    isplitr
    · ipureintro; simp
    iframe Hx Hxc Hy Hyc
    rw [← dfrac_own_half_half 1]
    isplitr
    · iapply ownSlice_nil
    isplitr
    · iapply ownSliceCap_nil
    iintro Hx Hxc Hy Hyc
    isplitl [Hx Hxc Hy Hyc]
    · unfold backing; iright; iexists _
      rw [dfrac_own_half_half 1]
      isplitl [Hx Hy]
      · iapply ((ownSlice_dfractional _ _).dfractional _ _).2; iframe
      iapply ((ownSliceCap_dfractional _).dfractional _ _).2; iframe
    ipureintro; trivial

end Perennial.math.big
