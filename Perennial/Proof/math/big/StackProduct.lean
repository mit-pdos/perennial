/- Products with live operands on the caller's scratch stack. -/
module

public import Perennial.Proof.math.big.WholeBuffer
public import Perennial.Proof.math.big.OwnedProduct
public import Perennial.Proof.math.big.OwnedSquare

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

abbrev stackSquare (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (b : GoSlice) (G : IProp GF) (s x : GoSlice) (ws xs : List w64) (d : DFrac),
    (∀ vs : List w64, covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* vs ∗
      x ↦*{d} xs ∗ ownSliceCap w64 x d))) → natNormalized xs → P (natValue xs) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗ G ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{d} xs ∗ ownSliceCap w64 x d }}
      (App (App (Val (s @!! nat.ty @!! go!"sqr")) (Val #p)) (Val #x))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ G ∗ backing s r ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{d} xs ∗ ownSliceCap w64 x d ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * natValue xs⌝ }}

abbrev stackProduct (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (b : GoSlice) (G : IProp GF) (s x y : GoSlice) (ws xs ys : List w64) (d e : DFrac),
    (∀ vs : List w64, covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* vs ∗
      x ↦*{d} xs ∗ ownSliceCap w64 x d ∗ y ↦*{e} ys ∗ ownSliceCap w64 y e))) → natNormalized xs → P (natValue xs) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ stackAfter p b ∗ G ∗
        s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗ x ↦*{d} xs ∗ ownSliceCap w64 x d ∗
        y ↦*{e} ys ∗ ownSliceCap w64 y e }}
      (App (App (App (Val (s @!! nat.ty @!! go!"mul")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, stackAfter p b ∗ G ∗ backing s r ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{d} xs ∗ ownSliceCap w64 x d ∗
        y ↦*{e} ys ∗ ownSliceCap w64 y e ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs * natValue ys⌝ }}

variable [package_sem : math.big.Assumptions]

theorem wp_stackSquare {P : Int → Prop}
    (kar : ∀ xs, natNormalized xs → P (natValue xs) → 80 ≤ xs.length → ∀ N, equalSquare (GF := GF) (hG := hG) N)
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulWW : mulWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_basicSqr : basicSqr.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG)) :
    stackSquare (GF := GF) (hG := hG) P := fun p b G s x ws xs d h norm small => by
  have sq := wp_square_lent wp_alias wp_make wp_norm wp_mulWW wp_basicMul wp_basicSqr wp_get wp_free
    p _ s x ws xs (some d) (by simp [sameInput]) (fun _ => squareLoan.after p b G s x xs d h) (kar xs norm small)
  simp only [productOperand] at sq
  iintro %Φ ⟨#Hpkg, Hp, HG, Hs, Hsc, Hx, Hxc⟩ HΦ
  wp_apply sq $$ [$Hp $HG $Hs $Hsc $Hx $Hxc] as %r ⟨%rs, ⟨Hp, HG⟩, Hb, Hr, Hrc, ⟨Hx, Hxc⟩, %hr⟩
  iapply HΦ; iexists rs; iframe; ipureintro; exact hr

theorem wp_stackProduct {P : Int → Prop}
    (large : ∀ xs, natNormalized xs → P (natValue xs) → 40 ≤ xs.length →
      (∀ N, fixedMul (GF := GF) (hG := hG) N) ∧ (∀ N, equalProduct (GF := GF) (hG := hG) N))
    (wp_alias : math.big.alias.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_mulAddWW : nat.mulAddWW.spec (GF := GF) (hG := hG))
    (wp_basicMul : basicMul.spec (GF := GF) (hG := hG))
    (wp_get : getStack.spec (GF := GF) (hG := hG))
    (wp_free : stack.free.spec (GF := GF) (hG := hG))
    (wp_save : stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : stack.nat.spec (GF := GF) (hG := hG))
    (wp_addTo : addTo.spec (GF := GF) (hG := hG)) :
    stackProduct (GF := GF) (hG := hG) P := fun p b G s x y ws xs ys d e h norm small => by
  have ordered := wp_mul_ordered wp_alias wp_make wp_norm wp_mulAddWW wp_basicMul
    wp_get wp_free wp_save wp_restore wp_nat wp_addTo
  by_cases hord : ys.length ≤ xs.length
  · have prod := ordered p _ s x y ws xs ys (some d) (some e) (by simp [sameInput]) (by simp [sameInput])
      (fun _ => productLoan.after p b G s x y xs ys d e h) hord (fun hl => large xs norm small (by omega))
    simp only [productOperand] at prod
    iintro %Φ ⟨#Hpkg, Hp, HG, Hs, Hsc, Hx, Hxc, Hy, Hyc⟩ HΦ
    wp_apply prod $$ [$Hp $HG $Hs $Hsc $Hx $Hxc $Hy $Hyc]
      as %r ⟨%rs, ⟨Hp, HG⟩, Hb, Hr, Hrc, ⟨Hx, Hxc⟩, ⟨Hy, Hyc⟩, %hr⟩
    iapply HΦ; iexists rs; iframe; ipureintro; exact hr
  have rev : ∀ vs : List w64, covers b (iprop(G ∗ wholeBuffer (GF := GF) s ↦* vs ∗
      y ↦*{e} ys ∗ ownSliceCap w64 y e ∗ x ↦*{d} xs ∗ ownSliceCap w64 x d)) := by
    intro vs
    unfold covers at *
    iintro ⟨HG, Hs, Hy, Hyc, Hx, Hxc⟩
    icases h vs $$ [$HG $Hs $Hx $Hxc $Hy $Hyc] with ⟨%us, Hu, Hclose⟩
    iexists us; iframe Hu
    iintro Hu
    icases Hclose $$ Hu with ⟨HG, Hs, Hx, Hxc, Hy, Hyc⟩
    iframe
  have prod := ordered p _ s y x ws ys xs (some e) (some d) (by simp [sameInput]) (by simp [sameInput])
    (fun _ => productLoan.after p b G s y x ys xs e d rev) (by omega) (fun hl => large xs norm small (by omega))
  simp only [productOperand] at prod
  wp_start as ⟨Hp, HG, Hs, Hsc, Hx, Hxc, Hy, Hyc⟩
  ihave %ix := ownSlice_len $$ Hx
  ihave %iy := ownSlice_len $$ Hy
  ihave %wx := ownSlice_wf $$ Hx
  ihave %wy := ownSlice_wf $$ Hy
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  rw [decide_eq_true (show sint.Z x.len < sint.Z y.len by word)]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply prod $$ [$Hp $HG $Hs $Hsc $Hy $Hyc $Hx $Hxc]
    as %r ⟨%rs, ⟨Hp, HG⟩, Hb, Hr, Hrc, ⟨Hy, Hyc⟩, ⟨Hx, Hxc⟩, %hr⟩
  iapply HΦ; iexists rs; iframe
  ipureintro
  rw [Int.mul_comm]; exact hr

end Perennial.math.big
