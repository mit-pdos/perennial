/- Calling large division with an owned scratch stack. -/
module

public import Perennial.Proof.math.big.LargeDivision
public import Perennial.Proof.math.big.ProductAlias

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_divLarge_owned {P : Int → Prop} (large : largeDivisionFor (GF := GF) (hG := hG) P)
    (p : Loc) (n : w64) (R : IProp GF) (z t x y : GoSlice)
    (ts xs ys : List w64) (dx dy : Option DFrac)
    (ax : sameInput dx t x ts xs) (ay : sameInput dy t y ts ys)
    (ny : natNormalized ys) (hn : 2 ≤ ys.length) (hl : ys.length ≤ xs.length)
    (ok : P (natValue ys)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p n ∗
        t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ operand dx x xs ∗ operand dy y ys ∗
        (operand dx x xs -∗ operand dy y ys -∗ R ∗ ∃ zs : List w64,
          z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1)) }}
      (App (App (App (App (Val (z @!! nat.ty @!! go!"divLarge")) (Val #p)) (Val #t)) (Val #x)) (Val #y))
    {{ (q r : GoSlice), RET (PairV #q #r); ∃ (qs rs : List w64),
        ownStack p n ∗ R ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ backing z q ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗
        ⌜natNormalized qs ∧ natNormalized rs ∧ natValue xs = natValue qs * natValue ys + natValue rs ∧
          natValue rs < natValue ys⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hp, Ht, Htc, Hx, Hy, Hret⟩ HΦ
  iunfold ownStack at Hp
  icases Hp with ⟨%base, %buf, Hp, Hb, Hc, %he⟩
  let b := base.w'
  let K := iprop(b ↦* buf ∗ (operand dx x xs -∗ operand dy y ys -∗ R ∗ ∃ zs : List w64,
    z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1)))
  let F := iprop(t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ operand dx x xs ∗ operand dy y ys ∗ K)
  let G := iprop(b ↦* buf ∗ R)
  have cf : covers b F := by
    unfold covers F K
    iintro ⟨Ht, Htc, Hx, Hy, Hb, Hret⟩
    iexists buf
    iframe Hb
    iintro Hb
    iframe
  have cg (q : GoSlice) (qs : List w64) :
      covers b (iprop(G ∗ backing z q ∗ ownSliceCap w64 q (DFrac.own 1) ∗ q ↦* qs)) := by
    unfold covers G
    iintro ⟨⟨Hb, HR⟩, Hzq, Hqc, Hq⟩
    iexists buf
    iframe Hb
    iintro Hb
    iframe
  have finish : (K ∗ operand dx x xs ∗ operand dy y ys ⊢ G ∗ ∃ zs : List w64,
      z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1)) := by
    unfold K G
    iintro ⟨⟨Hb, Hret⟩, Hx, Hy⟩
    icases Hret $$ Hx Hy with ⟨HR, Hz⟩
    iframe
  ihave Htop : (stackTop p b : IProp GF) $$ [Hp Hc]
  · unfold stackTop b; iframe
  ihave HF : F $$ [Ht Htc Hx Hy Hb Hret]
  · unfold F K b; iframe
  wp_apply large p b F G K z t x y ts xs ys dx dy ax ay ny hn hl ok cf cg (by constructor <;> iintro H <;> iexact H) finish
    $$ [$Htop $HF] as %q %r ⟨%qs, %rs, Hp, ⟨Hb, HR⟩, Hq, Hqc, Hback, Hr, Hrc, %hv⟩
  ihave Hp := stackAfter.close p b buf n he $$ [$Hp $Hb]
  iapply HΦ
  iexists qs, rs
  iframe
  ipureintro; exact hv



end Perennial.math.big
