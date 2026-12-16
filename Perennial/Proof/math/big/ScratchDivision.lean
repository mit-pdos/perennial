/- nat.rem allocates its quotient on the stack and keeps the remainder. -/
module

public import Perennial.Proof.math.big.DivisionAlias
public import Perennial.Proof.math.big.TableLoans
public import Perennial.Golang.Theory.MinMax

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_large_scratch {P : Int → Prop} (large : largeDivisionFor (GF := GF) (hG := hG) P)
    (p : Loc) (b a z t x y : GoSlice) (base zs ts xs ys : List w64) (dx dy : DFrac)
    (ny : natNormalized ys) (hn : 2 ≤ ys.length) (hl : ys.length ≤ xs.length) (small : P (natValue ys)) (hz : z.cap = z.len) :
    largeAt (GF := GF) p (iprop(stackAfter p b ∗ stackExtra a b z ∗ a ↦* base))
      (iprop(z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1) ∗ t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗
        x ↦*{dx} xs ∗ y ↦*{dy} ys))
      (iprop(x ↦*{dx} xs ∗ y ↦*{dy} ys)) z t x y xs ys := by
  unfold largeAt
  iintro %Φ ⟨#Hpkg, ⟨Hp, He, Ha⟩, Hz, Hzc, Ht, Htc, Hx, Hy⟩ HΦ
  iunfold stackAfter at Hp
  icases Hp with (Hp | Hp)
  rotate_left
  · let R : IProp GF := iprop(x ↦*{dx} xs ∗ y ↦*{dy} ys)
    have call := wp_divLarge_owned large p b.len R z t x y ts xs ys (some dx) (some dy)
      (by simp [sameInput]) (by simp [sameInput]) ny hn hl small
    simp only [operand] at call
    wp_apply call $$ [Hp Ht Htc Hx Hy Hz Hzc]
      as %q %r ⟨%qs, %rs, Hp, ⟨Hx, Hy⟩, Hq, Hqc, Hb, Hr, Hrc, %hv⟩
    · iframe Hp Ht Htc Hx Hy
      iintro Hx Hy
      unfold R; iframe
    iapply HΦ; iexists qs, rs; iframe
    isplitl [Hp]
    · unfold stackAfter; iright; iframe
    ipureintro; exact hv
  let K : IProp GF := iprop(stackExtra a b z ∗ a ↦* base ∗ z ↦* zs ∗ ownSliceCap w64 z (DFrac.own 1))
  let F := iprop(t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗ K)
  let R : IProp GF := iprop(stackExtra a b z ∗ a ↦* base ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys)
  have ca : covers a (iprop(a ↦* base) : IProp GF) := by
    unfold covers; iintro H; iexists base; iframe; iintro H; iframe
  have cf : covers b F := by
    have hc := covers_push a b z _ zs ca
    unfold covers F K at *
    iintro ⟨Ht, Htc, Hx, Hy, He, Ha, Hz, Hzc⟩
    icases hc $$ [$He $Ha $Hz] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb; icases Hclose $$ Hb with ⟨He, Ha, Hz⟩; iframe
  have cr (q : GoSlice) (qs : List w64) :
      covers b (iprop(R ∗ backing z q ∗ ownSliceCap w64 q (DFrac.own 1) ∗ q ↦* qs)) := by
    have hq := backing.lendWords (GF := GF) z q qs hz
    unfold covers R at *
    iintro ⟨⟨He, Ha, Hx, Hy⟩, Hback, Hqc, Hq⟩
    icases hq $$ [$Hback $Hq $Hqc] with ⟨%vs, Hz, Hret⟩
    have hc := covers_push a b z _ vs ca
    unfold covers at hc
    icases hc $$ [$He $Ha $Hz] with ⟨%ws, Hb, Hclose⟩
    iexists ws; iframe Hb
    iintro Hb
    icases Hclose $$ Hb with ⟨He, Ha, Hz⟩
    icases Hret $$ Hz with ⟨Hback, Hq, Hqc⟩; iframe
  have finish : (K ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys : IProp GF) ⊢ R ∗ ∃ us : List w64,
      z ↦* us ∗ ownSliceCap w64 z (DFrac.own 1) := by
    unfold K R
    iintro ⟨⟨He, Ha, Hz, Hzc⟩, Hx, Hy⟩
    iframe
  ihave HF : F $$ [Ht Htc Hx Hy He Ha Hz Hzc]
  · unfold F K; iframe
  wp_apply large p b F R K z t x y ts xs ys (some dx) (some dy) (by simp [sameInput])
    (by simp [sameInput]) ny hn hl small cf cr (by simp only [operand]; constructor <;> iintro H <;> iexact H)
    finish $$ [$Hp $HF] as %q %r ⟨%qs, %rs, Hp, ⟨He, Ha, Hx, Hy⟩, Hq, Hqc, Hb, Hr, Hrc, %hv⟩
  iapply HΦ; iexists qs, rs; iframe
  ipureintro; exact hv


variable [package_sem : math.big.Assumptions]

abbrev magnitudeRem : Prop :=
  ∀ (p : Loc) (sn : w64) (t x y : GoSlice) (ts xs ys : List w64) (dx dy : DFrac),
    natNormalized xs → natNormalized ys → ys ≠ [] →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗
        t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys }}
      (App (App (App (Val (t @!! nat.ty @!! go!"rem")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, ownStack p sn ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs % natValue ys⌝ }}

abbrev magnitudeRemFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (sn : w64) (t x y : GoSlice) (ts xs ys : List w64) (dx dy : DFrac),
    natNormalized xs → natNormalized ys → ys ≠ [] → P (natValue ys) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗
        t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys }}
      (App (App (App (Val (t @!! nat.ty @!! go!"rem")) (Val #p)) (Val #x)) (Val #y))
    {{ (r : GoSlice), RET #r; ∃ rs : List w64, ownStack p sn ∗
        r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ x ↦*{dx} xs ∗ ownSliceCap w64 x dx ∗ y ↦*{dy} ys ∗
        ⌜natNormalized rs ∧ natValue rs = natValue xs % natValue ys⌝ }}

theorem wp_magnitudeRemFor {P : Int → Prop}
    (large : largeDivisionFor (GF := GF) (hG := hG) P)
    (divW : nat.divW.spec (GF := GF) (hG := hG))
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG))
    (save : stack.save.spec (GF := GF) (hG := hG))
    (alloc : stack.nat.spec (GF := GF) (hG := hG))
    (restore : stack.restore.spec (GF := GF) (hG := hG)) :
    magnitudeRemFor (GF := GF) (hG := hG) P := fun p sn t x y ts xs ys dx dy nx ny ne small => by
  wp_start as ⟨Hp, Ht, Htc, Hx, Hxc, Hy⟩
  ihave %apart' := apart_owned t x ts xs dx $$ [$Ht $Htc $Hx $Hxc]
  ihave %lx := words_bound _ _ _ $$ Hx
  ihave %ly := words_bound _ _ _ $$ Hy
  unfold maxAddr at lx ly
  ihave %hx := ownSlice_len $$ Hx
  ihave %hy := ownSlice_len $$ Hy
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer
  wp_apply alias_spec t x
  wp_if_destruct
  · exact absurd Hif apart'
  iunfold ownStack at Hp
  icases Hp with ⟨%st, %base, Hp, Ha, Hac, %he⟩
  let a := st.w'
  wp_apply save p a $$ Hp as Hp
  wp_apply wp_max_int (W64 1) (x.len - (y.len - W64 1))
  let k := x.len - (y.len - W64 1)
  let count := if sint.Z k < sint.Z (W64 1) then W64 1 else k
  have hc : 0 ≤ sint.Z count ∧ sint.Z count + 3 < 2^63 := by unfold count k; split <;> word
  ihave Htop : (stackTop p a : IProp GF) $$ [Hp Hac]
  · unfold stackTop a; iframe
  wp_apply alloc p a base count hc.1 hc.2 $$ [$Htop $Ha]
    as %z ⟨%zs, %b, Hz, Hzc, %hz, Hp, Ha, He⟩
  let S := iprop(stackAfter p b ∗ stackExtra a b z ∗ a ↦* base : IProp GF)
  ihave HS : S $$ [Hp He Ha]
  · unfold S stackAfter; iframe He Ha; ileft; iframe
  have frame := division_frame (GF := GF) z t x y zs ts xs ys (some dx) (some dy)
    (by simp [divisionAlias]) (by simp [divisionAlias])
  simp only [operand] at frame
  have call := wp_divideAt large divW setWord set cmp get free p S _ _ z t x y xs ys nx ny ne frame small
    (fun _ hn hl => wp_large_scratch large p b a z t x y base zs ts xs ys dx dy ny hn hl small
      (hz.2.1.trans hz.1.symm))
  unfold divideAt at call
  rw (occs := .pos [2]) [method_unfold]
  wp_auto
  wp_apply call $$ [$HS $Hz $Hzc $Ht $Htc $Hx $Hy] as %q %r
    ⟨%qs, %rs, ⟨Hp, He, Ha⟩, ⟨Hx, Hy⟩, Hq, Hqc, Hb, Hr, Hrc, -, %nr, %eq, %lt⟩
  icases backing.recover z q qs (by rw [hz.1, hz.2.1]; exact ⟨hc.1, Int.le_refl _⟩)
    $$ [$Hb $Hq $Hqc] with ⟨%buf, Hz, -⟩
  wp_apply wp_pop restore p a b z buf $$ [$Hp $He $Hz] as Hp
  ihave Hp := stackAfter.close p a base sn he $$ [$Hp $Ha]
  iapply HΦ; iexists rs; iframe
  ipureintro; refine ⟨nr, ?_⟩
  rw [eq, Int.add_comm, Int.mul_comm, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (natValue_nonneg _) lt]

theorem wp_magnitudeRem
    (large : largeDivision (GF := GF) (hG := hG))
    (divW : nat.divW.spec (GF := GF) (hG := hG))
    (setWord : nat.setWord.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (alias_spec : alias.spec (GF := GF) (hG := hG))
    (save : stack.save.spec (GF := GF) (hG := hG))
    (alloc : stack.nat.spec (GF := GF) (hG := hG))
    (restore : stack.restore.spec (GF := GF) (hG := hG)) :
    magnitudeRem (GF := GF) (hG := hG) := fun p sn t x y ts xs ys dx dy nx ny ne =>
  wp_magnitudeRemFor (P := fun _ => True) large divW setWord set cmp get free alias_spec save alloc
    restore p sn t x y ts xs ys dx dy nx ny ne trivial

end Perennial.math.big
