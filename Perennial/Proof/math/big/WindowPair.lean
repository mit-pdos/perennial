/- The window scan swaps the output and scratch slices after each operation. -/
module

public import Perennial.Proof.math.big.TableLoans
public import Perennial.Proof.math.big.ExponentWindow
public import Perennial.Spec.math.big.nat__trunc

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

def pairBacking (t : GoSlice) (d : Bool) (s x : GoSlice) : IProp GF :=
  backing t (if d then s else x)

theorem pairBacking.swap (t : GoSlice) (d : Bool) (s x r : GoSlice)
    (hw : 0 ≤ sint.Z t.len ∧ sint.Z t.len ≤ sint.Z t.cap) :
    (pairBacking t d s x ∗ backing s r : IProp GF) ⊢ pairBacking t (!d) x r := by
  cases d <;> simp only [pairBacking, Bool.not_false, Bool.not_true, ↓reduceIte]
  · iintro ⟨H, -⟩; iframe
  apply backing.trans _ _ _ hw

theorem pairBacking.cover (t : GoSlice) (d : Bool) (s x : GoSlice) (ws xs : List w64)
    (ht : t.cap = t.len) :
    covers t (iprop(pairBacking (GF := GF) t d s x ∗ wholeBuffer (GF := GF) s ↦* ws ∗
      x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1))) := by
  unfold covers
  cases d <;> simp only [pairBacking, Bool.false_eq_true, ↓reduceIte]
  · have h := backing.lendWords (GF := GF) t x xs ht
    unfold covers at h
    iintro ⟨Hb, Hs, Hx, Hc⟩
    icases h $$ [$Hb $Hx $Hc] with ⟨%vs, Ht, Hclose⟩
    iexists vs; iframe Ht
    iintro Ht; icases Hclose $$ Ht with ⟨Hb, Hx, Hc⟩; iframe
  have h := backing.lendFull (GF := GF) t s ws ht
  unfold covers at h
  iintro ⟨Hb, Hs, Hx, Hc⟩
  icases h $$ [$Hb $Hs] with ⟨%vs, Ht, Hclose⟩
  iexists vs; iframe Ht
  iintro Ht; icases Hclose $$ Ht with ⟨Hb, Hs⟩; iframe

theorem pairBacking.lend {a b t : GoSlice} {base : List w64} {A P : IProp GF} {ts : List GoSlice}
    (frame : TableFrame a b base A (t::ts)) (h : lendsBuffers P ts)
    (d : Bool) (s x : GoSlice) (ws xs : List w64) (ht : t.cap = t.len) :
    covers b (iprop(A ∗ (pairBacking t d s x ∗ wholeBuffer (GF := GF) s ↦* ws ∗
      x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1)) ∗ P)) :=
  ((lendsBuffers.single (pairBacking.cover t d s x ws xs ht)).append h) b A frame.cover

def windowPair (zp tp : Loc) (t : GoSlice) (X M : Int) (d : Bool) (e : Nat) : IProp GF :=
  iprop(∃ (x s : GoSlice) (xs ws : List w64), zp ↦ x ∗ tp ↦ s ∗ pairBacking t d s x ∗
    s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗
    ⌜natNormalized xs ∧ natValue xs = X^e % M⌝)


theorem wp_windowSquare {P : Int → Prop} (sqr : stackSquare (GF := GF) (hG := hG) P)
    {a b t : GoSlice} {base : List w64} {A : IProp GF} {ts : List GoSlice}
    (frame : TableFrame a b base A (t::ts)) (p table : Loc) (X M : Int)
    (d : Bool) (s x : GoSlice) (ws xs : List w64) (ht : t.cap = t.len)
    (hw : 0 ≤ sint.Z t.len) (e : Nat) (he : natValue xs = X^e % M)
    (nx : natNormalized xs) (size : P (natValue xs)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗ A ∗ entries table X M 16 0 ts ∗
       pairBacking t d s x ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
       x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) }}
      (App (App (Val (s @!! nat.ty @!! go!"sqr")) (Val #p)) (Val #x))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ A ∗ entries table X M 16 0 ts ∗
       pairBacking t (!d) x r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
       x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗
       ⌜natNormalized rs ∧ natValue rs % M = X^(e*2) % M⌝ }} := by
  let G := iprop(A ∗ entries table X M 16 0 ts ∗ pairBacking t d s x)
  have cv (vs : List w64) : covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* vs ∗
      x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1))) := by
    have h := pairBacking.lend frame (entries.lend table X M 16 0 ts) d s x vs xs ht
    unfold covers G at *
    iintro ⟨⟨HA, HE, Hb⟩, Hs, Hx, Hxc⟩
    icases h $$ [$HA $Hb $Hs $Hx $Hxc $HE] with ⟨%bs, Hu, Hclose⟩
    iexists bs; iframe Hu
    iintro Hu
    icases Hclose $$ Hu with ⟨HA, ⟨Hb, Hs, Hx, Hxc⟩, HE⟩
    iframe
  iintro %Φ ⟨#Hpkg, Hp, HA, HE, Hb, Hs, Hsc, Hx, Hxc⟩ HΦ
  ihave HG : G $$ [HA HE Hb]
  · unfold G; iframe
  wp_apply sqr p b G s x ws xs (DFrac.own 1) cv nx size $$ [$Hp $HG $Hs $Hsc $Hx $Hxc]
    as %r ⟨%rs, Hp, HG, Hbr, Hr, Hrc, Hx, Hxc, %hr⟩
  unfold G
  icases HG with ⟨HA, HE, Hb⟩
  ihave Hb := pairBacking.swap t d s x r ⟨hw, by rw [ht]; omega⟩ $$ [$Hb $Hbr]
  iapply HΦ; iexists rs; iframe
  ipureintro; refine ⟨hr.1, ?_⟩
  rw [hr.2, he, ← Int.mul_emod, ← Int.pow_add, Nat.mul_two]


theorem wp_windowTrunc (trunc : nat.trunc.spec (GF := GF) (hG := hG))
    (t : GoSlice) (d : Bool) (s x : GoSlice) (xs : List w64) (u : w64)
    (ht : t.cap = t.len) (hw : 0 ≤ sint.Z t.len) (bound : u.toNat + 63 < 2^64)
    (X : Int) (e : Nat) (he : natNormalized xs ∧ natValue xs % 2^u.toNat = X^e % 2^u.toNat) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ pairBacking t d s x ∗
       x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) }}
      (App (App (Val (x @!! nat.ty @!! go!"trunc")) (Val #x)) (Val #u))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, pairBacking t d s r ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
       ⌜natNormalized rs ∧ natValue rs = X^e % 2^u.toNat⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hb, Hx, Hxc⟩ HΦ
  have cut := trunc x x xs xs none u (by simp [sameInput]) (fun _ => he.1) bound
  simp only [operand] at cut
  wp_apply cut $$ [$Hx $Hxc] as %r ⟨%rs, Hr, Hrc, Hbr, -, %hr⟩
  iapply HΦ; iexists rs; iframe Hr Hrc
  isplitl [Hb Hbr]
  · unfold pairBacking
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · iapply backing.trans t x r ⟨hw, by rw [ht]; omega⟩ $$ [$Hb $Hbr]
    iframe
  ipureintro; exact ⟨hr.1, hr.2.trans he.2⟩

theorem wp_windowProduct {P : Int → Prop} (prod : stackProduct (GF := GF) (hG := hG) P)
    {a b t : GoSlice} {base : List w64} {A : IProp GF} {ts : List GoSlice}
    (frame : TableFrame a b base A (t::ts)) (p table : Loc) (X M : Int)
    (d : Bool) (s x y : GoSlice) (ws xs ys : List w64) (ht : t.cap = t.len)
    (hw : 0 ≤ sint.Z t.len) (e : Nat) (he : natValue xs = X^e % M)
    (nx : natNormalized xs) (size : P (natValue xs))
    (i : Nat) (hi : i < ts.length) (hy : ts[i].cap = ts[i].len) (hv : natValue ys = X^i % M) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗ A ∗
       entries table X M 16 0 (ts.take i) ∗ backing ts[i] y ∗ entries table X M 16 (i+1) (ts.drop (i+1)) ∗
       pairBacking t d s x ∗ s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
       x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗ y ↦* ys ∗ ownSliceCap w64 y (DFrac.own 1) }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ A ∗
       entries table X M 16 0 (ts.take i) ∗ backing ts[i] y ∗ entries table X M 16 (i+1) (ts.drop (i+1)) ∗
       pairBacking t (!d) x r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
       x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗ y ↦* ys ∗ ownSliceCap w64 y (DFrac.own 1) ∗
       ⌜natNormalized rs ∧ natValue rs % M = X^(e+i) % M⌝ }} := by
  let G := iprop(A ∗ entries table X M 16 0 (ts.take i) ∗ backing ts[i] y ∗
    entries table X M 16 (i+1) (ts.drop (i+1)) ∗ pairBacking t d s x)
  have cv (vs : List w64) : covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* vs ∗
      x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗ y ↦* ys ∗ ownSliceCap w64 y (DFrac.own 1))) := by
    have h := pairBacking.lend frame (lendsBuffers.read table X M 16 ts i hi y ys hy) d s x vs xs ht
    unfold covers G at *
    iintro ⟨⟨HA, Hl, Hby, Hh, Hb⟩, Hs, Hx, Hxc, Hy, Hyc⟩
    icases h $$ [$HA $Hb $Hs $Hx $Hxc $Hl $Hby $Hy $Hyc $Hh] with ⟨%bs, Hu, Hclose⟩
    iexists bs; iframe Hu
    iintro Hu
    icases Hclose $$ Hu with ⟨HA, ⟨Hb, Hs, Hx, Hxc⟩, Hl, ⟨Hby, Hy, Hyc⟩, Hh⟩
    iframe
  iintro %Φ ⟨#Hpkg, Hp, HA, Hl, Hby, Hh, Hb, Hs, Hsc, Hx, Hxc, Hy, Hyc⟩ HΦ
  ihave HG : G $$ [HA Hl Hby Hh Hb]
  · unfold G; iframe
  wp_apply prod p b G s x y ws xs ys (DFrac.own 1) (DFrac.own 1) cv nx size
    $$ [$Hp $HG $Hs $Hsc $Hx $Hxc $Hy $Hyc]
    as %r ⟨%rs, Hp, HG, Hbr, Hr, Hrc, Hx, Hxc, Hy, Hyc, %hr⟩
  unfold G
  icases HG with ⟨HA, Hl, Hby, Hh, Hb⟩
  ihave Hb := pairBacking.swap t d s x r ⟨hw, by rw [ht]; omega⟩ $$ [$Hb $Hbr]
  iapply HΦ; iexists rs; iframe
  ipureintro; refine ⟨hr.1, ?_⟩
  rw [hr.2, he, hv, ← Int.mul_emod, ← Int.pow_add]

end Perennial.math.big
