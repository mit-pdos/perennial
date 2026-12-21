/- Go's extra strong Lucas test. -/
module

public import Perennial.Proof.math.big.OwnedProduct
public import Perennial.Proof.math.big.PrimeState
public import Perennial.Proof.math.big.LucasSafety
public import Perennial.Proof.math.big.JacobiAlgorithm
public import Perennial.Proof.math.big.MagnitudeRoot
public import Perennial.Proof.math.big.MagnitudePower
public import Perennial.Spec.math.big.nat__bit

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

def lucasResult (n : Int) (b : Bool) : Prop :=
  ∃ p, lucasFirst n p ∧
    ((jacobiSymbol (p*p-4) n = 0 ∧ (b = true ↔ n = p+2)) ∨
     (jacobiSymbol (p*p-4) n = 1 ∧ p = 40 ∧ floorRoot n * floorRoot n = n ∧ b = false) ∨
     (jacobiSymbol (p*p-4) n = -1 ∧ (b = true ↔ lucasPass n p)))

def lucasSafe (n : Int) : Prop :=
  lucasSearchBound n ∧ n%3 ≠ 0

theorem lucasResult.accept {n : Int} {b : Bool} (h : lucasResult n b)
    (hp : OddPrime n) (large : 5 ≤ n) : b = true := by
  obtain ⟨p,first,⟨zero,res⟩ | ⟨_,_,sq,_⟩ | ⟨neg,res⟩⟩ := h
  · have lo := first.1
    have hi := first.le large
    have dvd := Int.dvd_of_emod_eq_zero (hp.residues.zero _ zero)
    rw [show p*p-4 = (p-2)*(p+2) by grind] at dvd
    have ne : ¬n ∣ p-2 := by
      intro d
      have := Int.le_of_dvd (by omega : 0 < p-2) d
      omega
    have := Int.le_of_dvd (by omega : 0 < p+2) (Gauss.cancel_prime hp ne _ dvd)
    exact res.mpr (by omega)
  · have pos := floorRoot_pos (by omega : 0 < n)
    rcases hp.prime _ pos ⟨_,sq.symm⟩ with e | e
    · rw [e] at sq; omega
    rw [e] at sq
    have := Int.mul_lt_mul_of_pos_left (by omega : 1 < n) (by omega : 0 < n)
    omega
  · exact res.mpr (hp.lucas_pass large p neg)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev oneWordProduct : Prop :=
  ∀ (p : Loc) (n : w64) (z x y : GoSlice) (zs xs : List w64) (v : w64) (dx dy : Option DFrac),
    sameInput dx z x zs xs → sameInput dy z y zs [v] →
    magnitudeMulBackingAt (GF := GF) (hG := hG) p n z x y zs xs [v] dx dy

abbrev lucasFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (sn : w64) (n : GoSlice) (ns : List w64),
    natNormalized ns → 5 ≤ natValue ns → natValue ns % 2 = 1 →
    lucasSafe (natValue ns) → P (natValue ns) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗ n ↦* ns ∗
        ownSliceCap w64 n (DFrac.own 1) }}
      (App (Val (n @!! nat.ty @!! go!"probablyPrimeLucas")) (Val #p))
    {{ (result : Bool), RET #result; ownStack p sn ∗ n ↦* ns ∗
      ownSliceCap w64 n (DFrac.own 1) ∗ ⌜lucasResult (natValue ns) result⌝ }}

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem wp_lucasFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (jac : ∀ f g, jacobiArgsFor (GF := GF) (hG := hG) P f g)
    (root : magnitudeRootFor (GF := GF) (hG := hG) P)
    (mul : binaryMul (GF := GF) (hG := hG) P)
    (mulBuf : oneWordProduct (GF := GF) (hG := hG))
    (sqr : binarySqr (GF := GF) (hG := hG) P)
    (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (bitLen : nat.bitLen.spec (GF := GF) (hG := hG))
    (bit : nat.bit.spec (GF := GF) (hG := hG))
    (set : nat.setWord.spec (GF := GF) (hG := hG)) :
    lucasFor (GF := GF) (hG := hG) P := fun p sn n ns nn large odd safe size => by
  wp_start as ⟨Hp,Hn,Hnc⟩
  icases all_of_init $$ Hpkg with ⟨⟨⟨%one, %ptr, #Hone, #Ho, -⟩,-⟩,%two,%ed,%es,#Htwo,#Ht,-⟩
  ihave %present := stack_present p sn $$ Hp
  ihave %ln := ownSlice_len $$ Hn
  wp_auto
  have ne : ns ≠ [] := by intro he; rw [he,natValue] at large; omega
  obtain ⟨d,ds,rfl⟩ := List.exists_cons_of_ne_nil ne
  let N := natValue (d::ds)
  have reduced (z : Int) : P (z % N) :=
    down _ _ (Int.le_of_lt (Int.emod_lt_of_pos _ (by omega))) size
  have onev : natValue [W64 1] = 1 := rfl
  have twov : natValue [W64 2] = 2 := rfl
  simp only [List.length_cons] at ln
  rw [decide_eq_false (show n.len ≠ W64 0 by word)]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply cmp n one (d::ds) [W64 1] (DFrac.own 1) DFrac.discard (fun _ => nn)
    (by simp [natNormalized]) $$ [$Hn $Ho] as ⟨Hn,-⟩
  rw [onev,Int.sign_eq_one_of_pos (by omega)]
  wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z n.len by word)]
  wp_apply wp_load_slice_index n (sint.Z (W64 0)) (d::ds) (DFrac.own 1) d (by word)
    $$ [Hn] as Hn
  · iframe; ipureintro; rfl
  have parity := low_word_mod_two d ds
  rw [decide_eq_false (show d &&& W64 1 ≠ W64 0 by word)]
  wp_auto
  wp_apply wp_slice_literal (V := w64) (t := Word.ty) [W64 1]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl,Hsc⟩
  wp_auto
  rename_i da
  let literalSize := W64 (go.arrayLiteralSize [KeyedElement none (ElementExpression Word.ty #(W64 1))])
  let D := slice.mk sl literalSize literalSize
  irename : (da ↦ Int'.mk false D : IProp GF) => Hdval
  ihave HI : (∃ (a v : w64) (u : GoSlice) (us : List w64),
      "p" ∷ p_ptr ↦ a ∗ "Hsl" ∷ D ↦* [v] ∗
      "t1" ∷ t1_ptr ↦ u ∗ "Hu" ∷ u ↦* us ∗ "Huc" ∷ ownSliceCap w64 u (DFrac.own 1) ∗
      "%ha" ∷ ⌜lucasFirst N (uint.Z a)⌝ : IProp GF) $$ [p Hsl t1]
  · iexists W64 3,W64 1,slice.nil,([] : List w64)
    iframe
    isplitr; · iapply ownSlice_nil
    isplitr; · iapply ownSliceCap_nil
    ipureintro; change lucasFirst N 3; exact ⟨by decide,by intros; omega⟩
  wp_for HI
  have bound := ha.bound safe.1 large
  have low := ha.1
  rw [decide_eq_false (show ¬uint.Z (W64 10000) < uint.Z a by word)]
  wp_auto

  wp_apply wp_store_slice_index _ (sint.Z (W64 0)) [v] (a*a-W64 4) $$ [Hsl] as Hsl
  · iframe; ipureintro; simp
  let Δ := uint.Z a * uint.Z a - 4
  have lo : 9 ≤ uint.Z a * uint.Z a := by
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right low (by decide : (0:Int) ≤ 3)) (Int.mul_le_mul_of_nonneg_left low (by omega))
  have hi : uint.Z a * uint.Z a ≤ 100000000 := by
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right bound.1 (by omega)) (Int.mul_le_mul_of_nonneg_left bound.1 (by decide))
  have val : uint.Z (a*a-W64 4) = Δ := by unfold Δ; word
  have pos : 0 < Δ := by unfold Δ; omega
  have call := jac (some (D,[a*a-W64 4])) (some (n,d::ds)) da «$r0_ptr» Δ N odd
    (by rw [show (N.natAbs : Int) = N by unfold N; omega]; exact size)
  simp only [argument] at call
  wp_apply call $$ [Hdval Hsl Hsc «$r0» Hn Hnc] as ⟨⟨Hdval,Hsl,Hsc,-⟩,Hnv,Hn,Hnc,-⟩
  · iframe; ipureintro
    refine ⟨⟨pos,by rw [natValue,natValue,val,Int.mul_zero,Int.add_zero],?_⟩,by unfold N; omega,rfl,nn⟩
    have nz : a*a-W64 4 ≠ W64 0 := by word
    simp only [natNormalized]; simpa using nz
  have range := jacobi_range Δ N
  wp_if_destruct

  rotate_left
  have miss : jacobiSymbol Δ N ≠ -1 := by word
  wp_if_destruct
  · have zero : jacobiSymbol Δ N = 0 := by word
    wp_if_destruct
    · rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z n.len by word)]
      wp_apply wp_load_slice_index n (sint.Z (W64 0)) (d::ds) (DFrac.own 1) d (by word)
        $$ [Hn] as Hn
      · iframe; ipureintro; rfl
      wp_for_post
      iapply HΦ; iframe; ipureintro
      refine ⟨uint.Z a,ha,Or.inl ⟨zero,?_⟩⟩
      have e : ds = [] := List.eq_nil_of_length_eq_zero (by word)
      subst ds
      simp only [natValue,Int.mul_zero,Int.add_zero,decide_eq_true_eq]
      word
    wp_for_post
    iapply HΦ; iframe; ipureintro
    refine ⟨uint.Z a,ha,Or.inl ⟨zero,?_⟩⟩
    simp only [Bool.false_eq_true,false_iff]
    intro eq
    have small := (natValue_lt_word _ nn).mp (by omega)
    simp at small; subst ds; simp at ln; word
  have oneJ : jacobiSymbol Δ N = 1 := by word
  have advance (nsq : uint.Z a = 40 → floorRoot N * floorRoot N ≠ N) :
      lucasFirst N (uint.Z (a+W64 1)) := by
    rw [show uint.Z (a+W64 1) = uint.Z a + 1 by word]
    refine ⟨by omega,?_⟩
    intro q hq lt
    by_cases e : q = uint.Z a
    · subst q; exact ⟨oneJ,nsq⟩
    exact ha.2 q hq (by omega)
  by_cases forty : a = W64 40
  · rw [decide_eq_true forty]
    wp_auto
    wp_method_call
    wp_auto
    have rt := root p sn u n us (d::ds) (some (DFrac.own 1)) (by simp [sameInput]) nn size
    simp only [optionalStack,present,productOperand,↓reduceIte] at rt
    wp_apply rt $$ [$Hp $Hu $Huc $Hn $Hnc] as %x ⟨%xs,Hp,Hx,Hxc,⟨Hn,Hnc⟩,%nx,%vx⟩
    wp_method_call
    wp_auto
    have square := sqr p sn x x xs xs none (by simp [sameInput]) nx
      (by
        rw [vx]; refine down _ _ ?_ size
        have pos := floorRoot_pos (show 0 < natValue (d::ds) by omega)
        have le := (floorRoot_bounds (show 0 ≤ natValue (d::ds) by omega)).1
        exact Int.le_trans (by simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ floorRoot (natValue (d::ds)) by omega) (Int.le_of_lt pos)) le)
    simp only [magnitudeSqrAt,optionalStack,present,productOperand,↓reduceIte] at square
    wp_apply square $$ [$Hp $Hx $Hxc] as %y ⟨%ys,Hp,Hy,Hyc,-,%ny,%vy⟩
    wp_method_call
    wp_auto
    wp_apply cmp y n ys (d::ds) (DFrac.own 1) (DFrac.own 1) (fun _ => ny) (fun _ => nn)
      $$ [$Hy $Hn] as ⟨Hy,Hn⟩
    wp_if_destruct
    · wp_for_post
      iapply HΦ; iframe; ipureintro
      refine ⟨uint.Z a,ha,Or.inr (Or.inl ⟨oneJ,by word,?_,rfl⟩)⟩
      rw [← vx,← vy]; exact compare_equal.mp Hif
    wp_for_post
    iframe
    iexists a+W64 1,a*a-W64 4,y,ys; iframe
    ipureintro; apply advance; intro _ eq
    apply Hif; apply compare_equal.mpr
    rw [vy,vx]; exact eq
  · rw [decide_eq_false forty]
    wp_auto
    wp_for_post
    iframe
    iexists a+W64 1,a*a-W64 4,u,us; iframe
    ipureintro; apply advance; intro eq; exfalso; word
  have hit : jacobiSymbol Δ N = -1 := by word
  wp_for_post

  have plus := add slice.nil n one [] (d::ds) [W64 1] (some (DFrac.own 1)) (some DFrac.discard)
    (by simp [sameInput]) (by simp [sameInput]) nn (by simp [natNormalized]) slice.nil rfl rfl
  simp only [operand] at plus
  wp_apply plus $$ [Hn] as %s ⟨%ss,Hs,Hscap,-,Hn,-,%ns,%vs⟩
  · iframe Hn Ho; isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [onev] at vs
  wp_method_call
  wp_auto
  wp_apply trailing s ss (DFrac.own 1) ns $$ [$Hs] as %r ⟨Hs,%hr⟩
  rw [vs] at hr
  have re : r.toNat = (N+1).trailingZeros := by unfold N; word
  ihave %sz := words_bound _ _ _ $$ Hs
  ihave %slen := ownSlice_len $$ Hs
  unfold maxAddr at sz
  have rb : r.toNat < 2^63 := by
    have lt := natValue_lt_radix ss
    change natValue ss < ((2 : Int)^64)^ss.length at lt
    rw [← Int.pow_mul,vs] at lt
    have h : (N+1).trailingZeros < 64*ss.length := by
      apply Nat.lt_of_not_ge; intro h
      have le : (2 : Int)^(64*ss.length) ≤ 2^(N+1).trailingZeros := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h
      have pos : 0 < N+1 := by unfold N; omega
      have := Int.le_of_dvd pos (Int.two_pow_trailingZeros_dvd (Int.ne_of_gt pos))
      unfold N at *; omega
    word
  wp_method_call
  wp_auto
  have shift := rsh s s ss ss none r (by simp [sameInput]) ns
  simp only [operand] at shift
  wp_apply shift $$ [$Hs $Hscap] as %q ⟨%qs,Hq,Hqc,-,-,%nq,%vq⟩
  have qval : natValue qs = oddPart (N+1) := by
    rw [vq,vs,re,oddPart,Int.shiftRight_eq_div_pow]; push_cast; rfl
  have minusTwo := sub slice.nil n two [] (d::ds) [W64 2] (some (DFrac.own 1)) (some DFrac.discard)
    (by simp [sameInput]) (by simp [sameInput]) nn (by simp [natNormalized]) (by omega)
  simp only [operand] at minusTwo
  wp_apply minusTwo $$ [Hn] as %m ⟨%ms,Hm,Hmc,-,Hn,-,%nm,%vm⟩
  · iframe Hn Ht; isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [twov] at vm
  have init := set slice.nil [] a
  simp only [show a ≠ W64 0 by word,↓reduceIte] at init
  wp_apply init as %b ⟨Hb,Hbc,-⟩
  · isplitr; · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply set slice.nil [] (W64 2) as %w ⟨Hw,Hwc,-⟩
  · isplitr; · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_apply init as %z ⟨Hz,Hzc,-⟩
  · isplitr; · iapply ownSlice_nil
    iapply ownSliceCap_nil
  wp_method_call
  wp_auto
  wp_apply bitLen q qs (DFrac.own 1) nq $$ [$Hq] as %bits ⟨Hq,%hbits⟩
  have pq : 0 < natValue qs := by rw [qval]; exact (oddPart_bounds _ (by unfold N; omega)).1
  rw [ite_eq_right (by omega)] at hbits
  have start := lucasPrefix.start (s := natValue qs) (i := (sint.Z bits+1).toNat) (by omega)
  have av : natValue [a] = uint.Z a := by simp [natValue]
  have na : natNormalized [a] := by
    have nz : a ≠ W64 0 := by word
    simpa [natNormalized] using nz
  ihave HI : (∃ (i : w64) (x y t c : GoSlice) (xs ys ts cs : List w64),
    "i" ∷ i_ptr ↦ i ∗ "vk" ∷ vk_ptr ↦ x ∗ "vk1" ∷ vk1_ptr ↦ y ∗
    "t1" ∷ t1_ptr ↦ t ∗ "t2" ∷ t2_ptr ↦ c ∗
    "Hx" ∷ x ↦* xs ∗ "Hxc" ∷ ownSliceCap w64 x (DFrac.own 1) ∗
    "Hy" ∷ y ↦* ys ∗ "Hyc" ∷ ownSliceCap w64 y (DFrac.own 1) ∗
    "Htemp" ∷ t ↦* ts ∗ "Htc" ∷ ownSliceCap w64 t (DFrac.own 1) ∗
    "Hc" ∷ c ↦* cs ∗ "Hcc" ∷ ownSliceCap w64 c (DFrac.own 1) ∗
    "%hi" ∷ ⌜-1 ≤ sint.Z i ∧ natNormalized xs ∧ natNormalized ys ∧
      natValue xs = lucasV (uint.Z a) (lucasPrefix (natValue qs) (sint.Z i+1).toNat) % N ∧
      natValue ys = lucasV (uint.Z a) (lucasPrefix (natValue qs) (sint.Z i+1).toNat+1) % N⌝ :
      IProp GF) $$ [i vk vk1 Hw Hwc Hz Hzc t1 t2 Hu Huc]
  · iexists bits,w,z,u,slice.nil,[W64 2],[a],us,([] : List w64)
    iframe
    isplitr; · iapply ownSlice_nil
    isplitr; · iapply ownSliceCap_nil
    ipureintro
    refine ⟨by word,by simp [natNormalized],na,?_⟩
    rw [start,twov,av]
    exact ⟨(Int.emod_eq_of_lt (by decide) (by unfold N; omega)).symm,
      (Int.emod_eq_of_lt (by omega) (by omega)).symm⟩
  wp_for HI
  obtain ⟨ilo,nx,ny,vx,vy⟩ := hi
  by_cases active : sint.Z (W64 0) ≤ sint.Z i
  · rw [decide_eq_true active,ite_eq_left rfl]
    wp_auto
    wp_method_call
    wp_auto
    wp_apply bit q qs (DFrac.own 1) i $$ [$Hq] as Hq
    wp_if_destruct
    · wp_method_call
      wp_auto
      have prod := mul p sn t x y ts xs ys (some (DFrac.own 1)) (some (DFrac.own 1))
        (by simp [sameInput]) (by simp [sameInput]) ny (by rw [vy]; exact reduced _)
      simp only [magnitudeMulAt,optionalStack,present,productOperand,↓reduceIte] at prod
      wp_apply prod $$ [$Hp $Htemp $Htc $Hx $Hxc $Hy $Hyc] as %t'
        ⟨%ts',Hp,Htemp,Htc,⟨Hx,Hxc⟩,⟨Hy,Hyc⟩,%nt',%vt'⟩
      wp_method_call
      wp_auto
      have sum := add t' t' n ts' ts' (d::ds) none (some (DFrac.own 1))
        (by simp [sameInput]) (by simp [sameInput]) nt' nn t' rfl rfl
      simp only [operand] at sum
      wp_apply sum $$ [$Htemp $Htc $Hn] as %f ⟨%fs,Htemp,Htc,-,-,Hn,%nf,%vf⟩
      wp_method_call
      wp_auto
      have diff := sub f f b fs fs [a] none (some (DFrac.own 1))
        (by simp [sameInput]) (by simp [sameInput]) nf na
        (by have := natValue_nonneg ts'; unfold N at bound; omega)
      simp only [operand] at diff
      wp_apply diff $$ [$Htemp $Htc $Hb] as %g ⟨%gs,Htemp,Htc,-,-,Hb,%ng,%vg⟩
      wp_method_call
      wp_auto
      have frame := division_frame (GF := GF) c y g n cs ys gs (d::ds)
        (some (DFrac.own 1)) (some (DFrac.own 1)) (by simp [divisionAlias]) (by simp [divisionAlias])
      have reduce := div p sn _ _ _ _ _ _ _ _ ng nn ne size frame
      simp only [optionalStack,present,operand,↓reduceIte] at reduce
      wp_apply reduce $$ [$Hp $Hc $Hcc $Hy $Hyc $Htemp $Hn] as %c' %y'
        ⟨%cs',%ys',Hp,⟨Htemp,Hn⟩,Hc,Hcc,-,Hy,Hyc,-,%ny',%eq,%lt⟩
      let k := lucasPrefix (natValue qs) (sint.Z i+1).toNat
      have valOdd : natValue ys' = lucasV (uint.Z a) (2*k+1) % N := by
        have red : natValue ys' = natValue gs % N := by
          rw [eq,Int.add_comm,Int.mul_comm]
          unfold N
          rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (natValue_nonneg _) lt]
        rw [red,vg,vf,vt',vx,vy,av]
        exact lucas_odd N _ k
      wp_method_call
      wp_auto
      have square := sqr p sn g x gs xs (some (DFrac.own 1)) (by simp [sameInput]) nx
        (by rw [vx]; exact reduced _)
      simp only [magnitudeSqrAt,optionalStack,present,productOperand,↓reduceIte] at square
      wp_apply square $$ [$Hp $Htemp $Htc $Hx $Hxc] as %h
        ⟨%hs,Hp,Htemp,Htc,⟨Hx,Hxc⟩,%nh,%vh⟩
      wp_method_call
      wp_auto
      have plusM := add h h m hs hs ms none (some (DFrac.own 1))
        (by simp [sameInput]) (by simp [sameInput]) nh nm h rfl rfl
      simp only [operand] at plusM
      wp_apply plusM $$ [$Htemp $Htc $Hm] as %l ⟨%ls,Htemp,Htc,-,-,Hm,%nl,%vl⟩
      wp_method_call
      wp_auto
      have frame2 := division_frame (GF := GF) c' x l n cs' xs ls (d::ds)
        (some (DFrac.own 1)) (some (DFrac.own 1)) (by simp [divisionAlias]) (by simp [divisionAlias])
      have reduce2 := div p sn _ _ _ _ _ _ _ _ nl nn ne size frame2
      simp only [optionalStack,present,operand,↓reduceIte] at reduce2
      wp_apply reduce2 $$ [$Hp $Hc $Hcc $Hx $Hxc $Htemp $Hn] as %c'' %x'
        ⟨%cs'',%xs',Hp,⟨Htemp,Hn⟩,Hc,Hcc,-,Hx,Hxc,-,%nx',%eq2,%lt2⟩
      have valEven : natValue xs' = lucasV (uint.Z a) (2*k) % N := by
        have red : natValue xs' = natValue ls % N := by
          rw [eq2,Int.add_comm,Int.mul_comm]
          unfold N
          rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (natValue_nonneg _) lt2]
        rw [red,vl,vh,vx,vm]
        exact lucas_even N _ k
      wp_for_post
      iframe
      iexists i-W64 1,x',y',l,c'',xs',ys',ls,cs''; iframe
      ipureintro
      refine ⟨by word,nx',ny',?_⟩
      have step := lucasPrefix.step (Int.le_of_lt pq) i.toNat
      have zero : bitAt (natValue qs) i.toNat = 0 := by unfold bitAt at *; word
      rw [zero,show i.toNat+1 = (sint.Z i+1).toNat by word] at step
      rw [show (sint.Z (i-W64 1)+1).toNat = i.toNat by word,step]
      exact ⟨valEven,valOdd⟩
    wp_method_call
    wp_auto
    have prod := mul p sn t x y ts xs ys (some (DFrac.own 1)) (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput]) ny (by rw [vy]; exact reduced _)
    simp only [magnitudeMulAt,optionalStack,present,productOperand,↓reduceIte] at prod
    wp_apply prod $$ [$Hp $Htemp $Htc $Hx $Hxc $Hy $Hyc] as %t'
      ⟨%ts',Hp,Htemp,Htc,⟨Hx,Hxc⟩,⟨Hy,Hyc⟩,%nt',%vt'⟩
    wp_method_call
    wp_auto
    have sum := add t' t' n ts' ts' (d::ds) none (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput]) nt' nn t' rfl rfl
    simp only [operand] at sum
    wp_apply sum $$ [$Htemp $Htc $Hn] as %f ⟨%fs,Htemp,Htc,-,-,Hn,%nf,%vf⟩
    wp_method_call
    wp_auto
    have diff := sub f f b fs fs [a] none (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput]) nf na
      (by have := natValue_nonneg ts'; unfold N at bound; omega)
    simp only [operand] at diff
    wp_apply diff $$ [$Htemp $Htc $Hb] as %g ⟨%gs,Htemp,Htc,-,-,Hb,%ng,%vg⟩
    wp_method_call
    wp_auto
    have frame := division_frame (GF := GF) c x g n cs xs gs (d::ds)
      (some (DFrac.own 1)) (some (DFrac.own 1)) (by simp [divisionAlias]) (by simp [divisionAlias])
    have reduce := div p sn _ _ _ _ _ _ _ _ ng nn ne size frame
    simp only [optionalStack,present,operand,↓reduceIte] at reduce
    wp_apply reduce $$ [$Hp $Hc $Hcc $Hx $Hxc $Htemp $Hn] as %c' %x'
      ⟨%cs',%xs',Hp,⟨Htemp,Hn⟩,Hc,Hcc,-,Hx,Hxc,-,%nx',%eq,%lt⟩
    let k := lucasPrefix (natValue qs) (sint.Z i+1).toNat
    have valOdd : natValue xs' = lucasV (uint.Z a) (2*k+1) % N := by
      have red : natValue xs' = natValue gs % N := by
        rw [eq,Int.add_comm,Int.mul_comm]
        unfold N
        rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (natValue_nonneg _) lt]
      rw [red,vg,vf,vt',vx,vy,av]
      exact lucas_odd N _ k
    wp_method_call
    wp_auto
    have square := sqr p sn g y gs ys (some (DFrac.own 1)) (by simp [sameInput]) ny
      (by rw [vy]; exact reduced _)
    simp only [magnitudeSqrAt,optionalStack,present,productOperand,↓reduceIte] at square
    wp_apply square $$ [$Hp $Htemp $Htc $Hy $Hyc] as %h
      ⟨%hs,Hp,Htemp,Htc,⟨Hy,Hyc⟩,%nh,%vh⟩
    wp_method_call
    wp_auto
    have plusM := add h h m hs hs ms none (some (DFrac.own 1))
      (by simp [sameInput]) (by simp [sameInput]) nh nm h rfl rfl
    simp only [operand] at plusM
    wp_apply plusM $$ [$Htemp $Htc $Hm] as %l ⟨%ls,Htemp,Htc,-,-,Hm,%nl,%vl⟩
    wp_method_call
    wp_auto
    have frame2 := division_frame (GF := GF) c' y l n cs' ys ls (d::ds)
      (some (DFrac.own 1)) (some (DFrac.own 1)) (by simp [divisionAlias]) (by simp [divisionAlias])
    have reduce2 := div p sn _ _ _ _ _ _ _ _ nl nn ne size frame2
    simp only [optionalStack,present,operand,↓reduceIte] at reduce2
    wp_apply reduce2 $$ [$Hp $Hc $Hcc $Hy $Hyc $Htemp $Hn] as %c'' %y'
      ⟨%cs'',%ys',Hp,⟨Htemp,Hn⟩,Hc,Hcc,-,Hy,Hyc,-,%ny',%eq2,%lt2⟩
    have valEven : natValue ys' = lucasV (uint.Z a) (2*k+1+1) % N := by
      have red : natValue ys' = natValue ls % N := by
        rw [eq2,Int.add_comm,Int.mul_comm]
        unfold N
        rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (natValue_nonneg _) lt2]
      rw [red,vl,vh,vy,vm]
      rw [show 2*k+1+1 = 2*(k+1) by omega]; exact lucas_even N _ (k+1)
    wp_for_post
    iframe
    iexists i-W64 1,x',y',l,c'',xs',ys',ls,cs''; iframe
    ipureintro
    refine ⟨by word,nx',ny',?_⟩
    have step := lucasPrefix.step (Int.le_of_lt pq) i.toNat
    have onebit : bitAt (natValue qs) i.toNat = 1 := by unfold bitAt at *; word
    rw [onebit,show i.toNat+1 = (sint.Z i+1).toNat by word] at step
    rw [show (sint.Z (i-W64 1)+1).toNat = i.toNat by word,step]
    exact ⟨valOdd,valEven⟩
  rw [decide_eq_false active,ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto

  have exit : sint.Z i = -1 := by word
  rw [exit] at vx vy
  simp only [show (-1+1:Int).toNat = 0 by decide,lucasPrefix,Nat.pow_zero,Nat.div_one,qval] at vx vy
  wp_method_call
  wp_auto
  wp_apply cmp x two xs [W64 2] (DFrac.own 1) DFrac.discard (fun _ => nx)
    (by simp [natNormalized]) $$ [$Hx $Ht] as ⟨Hx,-⟩
  rw [twov]
  let test := decide (natValue xs = 2 ∨ natValue xs = N-2)
  wp_bind (If _ (Val #true) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #test⌝ ∗ x ↦* xs ∗ m ↦* ms ∗
    vk_ptr ↦ x ∗ nm2_ptr ↦ m))) $$ [Hx Hm vk nm2]
  · wp_if_destruct
    · iframe; ipureintro; unfold test; rw [decide_eq_true (Or.inl (compare_equal.mp Hif))]
    wp_method_call
    wp_auto
    wp_apply cmp x m xs ms (DFrac.own 1) (DFrac.own 1) (fun _ => nx) (fun _ => nm)
      $$ [$Hx $Hm] as ⟨Hx,Hm⟩
    iframe; ipureintro
    unfold test N
    simp only [vm,compare_equal,mt compare_equal.mpr Hif,false_or]
  iintro %ret ⟨%hr',Hx,Hm,vk,nm2⟩
  subst ret
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(ownStack p sn ∗ n ↦* (d::ds) ∗
    ((⌜ret = returnVal #() ∧ lucasInitial N (uint.Z a)⌝ ∗ «$res0_ptr» ↦ true) ∨
     (⌜ret = executeVal ∧ ¬lucasInitial N (uint.Z a)⌝ ∗ stk_ptr ↦ p ∗ n_ptr ↦ n ∗
       «$res0_ptr» ↦ zero_val Bool ∗ vk_ptr ↦ x ∗ x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗
       ∃ (t c : GoSlice) (ts cs : List w64), t1_ptr ↦ t ∗ t2_ptr ↦ c ∗
         t ↦* ts ∗ ownSliceCap w64 t (DFrac.own 1) ∗ c ↦* cs ∗ ownSliceCap w64 c (DFrac.own 1))))))
    $$ [Hp Hn stk n «$res0» vk Hx Hxc vk1 Hy Hyc t1 t2 Htemp Htc Hc Hcc natP Hb Hbc]
  · by_cases yes : test = true
    · ihave %wt := ownSlice_wf $$ Htemp
      ihave %wc := ownSlice_wf $$ Hc
      rw [yes]
      wp_auto
      wp_method_call
      wp_auto
      have prod := mulBuf p sn t x b ts xs a (some (DFrac.own 1)) (some (DFrac.own 1))
        (by simp [sameInput]) (by simp [sameInput])
      simp only [magnitudeMulBackingAt,optionalStack,present,productOperand,↓reduceIte] at prod
      wp_apply prod $$ [$Hp $Htemp $Htc $Hx $Hxc $Hb $Hbc] as %f
        ⟨%fs,Hp,Hbf,Hf,Hfc,⟨Hx,Hxc⟩,⟨Hb,Hbc⟩,%nf,%vf⟩
      wp_method_call
      wp_auto
      have shift2 := lsh c y cs ys (some (DFrac.own 1)) (W64 1) (by simp [sameInput]) ny
      simp only [operand] at shift2
      wp_apply shift2 $$ [$Hc $Hcc $Hy] as %g ⟨%gs,Hg,Hgc,Hbg,Hy,%ng,%vg⟩
      wp_method_call
      wp_auto
      wp_apply cmp f g fs gs (DFrac.own 1) (DFrac.own 1) (fun _ => nf) (fun _ => ng)
        $$ [$Hf $Hg] as ⟨Hf,Hg⟩
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
        ∃ (l h : GoSlice) (ls hs : List w64),
          t1_ptr ↦ l ∗ t2_ptr ↦ h ∗ l ↦* ls ∗ ownSliceCap w64 l (DFrac.own 1) ∗
          h ↦* hs ∗ ownSliceCap w64 h (DFrac.own 1) ∗
          ⌜(l = f ∧ h = g) ∨ (l = g ∧ h = f)⌝ ∗
          ⌜natNormalized ls ∧ natNormalized hs ∧ natValue hs ≤ natValue ls ∧
            (natValue ls % N = natValue hs % N ↔ natValue fs % N = natValue gs % N)⌝)))
        $$ [t1 t2 Hf Hfc Hg Hgc]
      · wp_if_destruct
        · isplitr; · ipureintro; trivial
          iexists g,f,gs,fs; iframe; ipureintro
          refine ⟨Or.inr ⟨rfl,rfl⟩,ng,nf,?_,eq_comm⟩
          apply Int.le_of_not_gt; intro lt
          rw [Int.sign_eq_one_of_pos (by omega)] at Hif
          exact absurd Hif (by decide)
        isplitr; · ipureintro; trivial
        iexists f,g,fs,gs; iframe; ipureintro
        refine ⟨Or.inl ⟨rfl,rfl⟩,nf,ng,?_,Iff.rfl⟩
        apply Int.le_of_not_gt; intro lt
        rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
        exact Hif (by decide)
      iintro %ret ⟨%he,%l,%h,%ls,%hs,t1,t2,Hl,Hlc,Hh,Hhc,%sw,%nl,%nh,%le,%iff⟩
      subst ret
      ihave %wl := ownSlice_wf $$ Hl
      ihave %wh := ownSlice_wf $$ Hh
      wp_auto
      wp_method_call
      wp_auto
      have diff := sub l l h ls ls hs none (some (DFrac.own 1))
        (by simp [sameInput]) (by simp [sameInput]) nl nh le
      simp only [operand] at diff
      wp_apply diff $$ [$Hl $Hlc $Hh] as %j ⟨%js,Hj,Hjc,Hbj,-,Hh,%nj,%vj⟩
      wp_method_call
      wp_auto
      have frame := division_frame (GF := GF) h y j n hs ys js (d::ds)
        (some (DFrac.own 1)) (some (DFrac.own 1)) (by simp [divisionAlias]) (by simp [divisionAlias])
      have reduce := div p sn _ _ _ _ _ _ _ _ nj nn ne size frame
      simp only [optionalStack,present,operand,↓reduceIte] at reduce
      wp_apply reduce $$ [$Hp $Hh $Hhc $Hy $Hyc $Hj $Hn] as %c' %y'
        ⟨%cs',%ys',Hp,⟨Hj,Hn⟩,Hc,Hcc,Hbq,Hy,Hyc,-,%ny',%eq,%lt⟩
      have red : natValue ys' = natValue js % N := by
        rw [eq,Int.add_comm,Int.mul_comm]
        unfold N
        rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (natValue_nonneg _) lt]
      have both : lucasInitial N (uint.Z a) ↔ natValue ys' = 0 := by
        rw [red,vj,← Int.emod_eq_emod_iff_emod_sub_eq_zero,iff,vf,vg,av]
        have ok := of_decide_eq_true yes
        rw [vx] at ok
        simp only [lucasInitial,lucasTerm,lucasIndex,Nat.pow_zero,Nat.mul_one,and_iff_right ok]
        rw [vx,vy,show (W64 1).toNat = 1 by decide,Int.pow_one,Int.mul_comm _ (uint.Z a),
          Int.mul_comm _ (2:Int),Int.mul_emod,Int.mul_emod 2,Int.mul_emod (uint.Z a) (_%N),
          Int.mul_emod 2 (_%N),Int.emod_emod,Int.emod_emod]
      ihave %ly := ownSlice_len $$ Hy
      wp_if_destruct
      · iframe Hp Hn; ileft; iframe; ipureintro
        have empty : ys' = [] := List.eq_nil_of_length_eq_zero (by word)
        exact ⟨by simp,both.mpr (by rw [empty,natValue])⟩
      iframe Hp Hn; iright; iframe stk n «$res0» vk Hx Hxc
      isplitr
      · ipureintro
        refine ⟨by simp,mt both.mp (Int.ne_of_gt (natValue_pos _ ?_ ny'))⟩
        intro e; rw [e] at ly; simp at ly; word
      icases backing.recover l j js wl $$ [$Hbj $Hj $Hjc] with ⟨%os,Hl,Hlc⟩
      icases backing.recover h c' cs' wh $$ [$Hbq $Hc $Hcc] with ⟨%ps,Hh,Hhc⟩
      rcases sw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · icases backing.recover t l os wt $$ [$Hbf $Hl $Hlc] with ⟨%ts0,Ht0,Ht0c⟩
        icases backing.recover c h ps wc $$ [$Hbg $Hh $Hhc] with ⟨%cs0,Hc0,Hc0c⟩
        iexists t,c,ts0,cs0; iframe
      icases backing.recover t h ps wt $$ [$Hbf $Hh $Hhc] with ⟨%ts0,Ht0,Ht0c⟩
      icases backing.recover c l os wc $$ [$Hbg $Hl $Hlc] with ⟨%cs0,Hc0,Hc0c⟩
      iexists t,c,ts0,cs0; iframe
    rw [show test = false by cases e : test <;> simp_all only [not_true_eq_false]]
    wp_auto
    iframe Hp Hn; iright; iframe stk n «$res0» vk Hx Hxc
    isplitr
    · ipureintro
      refine ⟨by simp,fun he => yes (decide_eq_true ?_)⟩
      rw [vx]
      simpa only [lucasTerm,lucasIndex,Nat.pow_zero,Nat.mul_one] using he.1
    iexists t,c,ts,cs; iframe
  iintro %ret ⟨Hp,Hn,Hcase⟩
  icases Hcase with (⟨%hr0,Hret⟩ | ⟨%hr0,stk,n,Hret,vk,Hx,Hxc,%t',%c',%ts',%cs',t1,t2,Htemp,Htc,Hc,Hcc⟩)
  · rw [hr0.1]
    wp_auto
    iapply HΦ; iframe; ipureintro
    exact ⟨_,ha,Or.inr (Or.inr ⟨hit,iff_of_true rfl (Or.inl hr0.2)⟩)⟩
  rw [hr0.1]
  wp_auto
  have first : ¬lucasInitial N (uint.Z a) := hr0.2
  have value : natValue xs = lucasTerm N (uint.Z a) 0 := by
    simpa only [lucasTerm,lucasIndex,Nat.pow_zero,Nat.mul_one] using vx
  ihave HI : (∃ (j : w64) (v w z : GoSlice) (vs ws zs : List w64),
    "t" ∷ t_ptr ↦ j ∗ "vk" ∷ vk_ptr ↦ v ∗ "t1" ∷ t1_ptr ↦ w ∗ "t2" ∷ t2_ptr ↦ z ∗
    "Hv" ∷ v ↦* vs ∗ "Hvc" ∷ ownSliceCap w64 v (DFrac.own 1) ∗
    "Hw" ∷ w ↦* ws ∗ "Hwc" ∷ ownSliceCap w64 w (DFrac.own 1) ∗
    "Hz" ∷ z ↦* zs ∗ "Hzc" ∷ ownSliceCap w64 z (DFrac.own 1) ∗
    "%hj" ∷ ⌜0 ≤ sint.Z j ∧ natNormalized vs ∧ natValue vs = lucasTerm N (uint.Z a) j.toNat ∧
      ∀ i < j.toNat, lucasTerm N (uint.Z a) i ≠ 0⌝ : IProp GF)
      $$ [t vk t1 t2 Hx Hxc Htemp Htc Hc Hcc]
  · iexists W64 0,x,t',c',xs,ts',cs'
    iframe
    ipureintro; exact ⟨by decide,nx,value,fun _ h => by change _ < 0 at h; omega⟩
  wp_for HI
  obtain ⟨loJ,nv,vv,prev⟩ := hj
  by_cases more : sint.Z j < sint.Z (r-W64 1)
  · rw [decide_eq_true more,ite_eq_left rfl]
    have jm : j.toNat < (N+1).trailingZeros - 1 := by rw [← re]; word
    ihave %lv := ownSlice_len $$ Hv
    wp_auto
    wp_if_destruct
    · have empty : vs = [] := List.eq_nil_of_length_eq_zero (by word)
      wp_for_post
      iapply HΦ; iframe; ipureintro
      refine ⟨_,ha,Or.inr (Or.inr ⟨hit,iff_of_true rfl (Or.inr ⟨_,jm,?_⟩)⟩)⟩
      rw [← vv,empty,natValue]
    have nz : 0 < natValue vs := natValue_pos _ (by intro e; rw [e] at lv; simp at lv; word) nv
    wp_bind (If _ _ (Val #false))
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (natValue vs = 2))⌝ ∗
      v ↦* vs ∗ vk_ptr ↦ v))) $$ [Hv vk]
    · wp_if_destruct
      · have len : vs.length = 1 := by word
        obtain ⟨e,rfl⟩ := List.length_eq_one_iff.mp len
        rw [ite_eq_left (by word)]
        wp_apply wp_load_slice_index v (sint.Z (W64 0)) [e] (DFrac.own 1) e (by word)
          $$ [Hv] as Hv
        · iframe; ipureintro; rfl
        iframe; ipureintro
        have eq : e = W64 2 ↔ natValue [e] = 2 := by simp [natValue]; word
        simp only [eq]
      have ne2 : natValue vs ≠ 2 := by
        intro eq
        have small := (natValue_lt_word _ nv).mp (by omega)
        have len : vs.length = 1 := by
          have : vs ≠ [] := by intro e; rw [e,natValue] at nz; omega
          have := List.length_pos_iff.mpr this
          omega
        word
      rw [decide_eq_false ne2]; iframe; ipureintro; rfl
    iintro %ret ⟨%he,Hv,vk⟩
    subst ret
    wp_auto
    wp_if_destruct
    · have fixed := lucas_fixed (by unfold N; omega : 2 < N) (vv.symm.trans Hif) first prev
      wp_for_post
      iapply HΦ; iframe; ipureintro
      exact ⟨_,ha,Or.inr (Or.inr ⟨hit,iff_of_false (by decide) fixed⟩)⟩
    wp_method_call
    wp_auto
    have square := sqr p sn w v ws vs (some (DFrac.own 1)) (by simp [sameInput]) nv
      (by rw [vv]; exact reduced _)
    simp only [magnitudeSqrAt,optionalStack,present,productOperand,↓reduceIte] at square
    wp_apply square $$ [$Hp $Hw $Hwc $Hv $Hvc] as %f
      ⟨%fs,Hp,Hw,Hwc,⟨Hv,Hvc⟩,%nf,%vf⟩
    wp_method_call
    wp_auto
    have ne1 := lucas_term_ne_one large odd safe.2 hit j.toNat
    have le : natValue [W64 2] ≤ natValue fs := by
      rw [twov,vf]
      exact Int.le_trans (by unfold N at vv; omega : 2 ≤ natValue vs)
        (by simpa using Int.mul_le_mul_of_nonneg_right (show 1 ≤ natValue vs by omega) (Int.le_of_lt nz))
    have diff := sub f f two fs fs [W64 2] none (some DFrac.discard)
      (by simp [sameInput]) (by simp [sameInput]) nf (by simp [natNormalized]) le
    simp only [operand] at diff
    wp_apply diff $$ [$Hw $Hwc $Ht] as %g ⟨%gs,Hw,Hwc,-,-,-,%ng,%vg⟩
    wp_method_call
    wp_auto
    have frame := division_frame (GF := GF) z v g n zs vs gs (d::ds)
      (some (DFrac.own 1)) (some (DFrac.own 1)) (by simp [divisionAlias]) (by simp [divisionAlias])
    have reduce := div p sn _ _ _ _ _ _ _ _ ng nn ne size frame
    simp only [optionalStack,present,operand,↓reduceIte] at reduce
    wp_apply reduce $$ [$Hp $Hz $Hzc $Hv $Hvc $Hw $Hn] as %z' %v'
      ⟨%zs',%vs',Hp,⟨Hw,Hn⟩,Hz,Hzc,-,Hv,Hvc,-,%nv',%eq,%lt⟩
    wp_for_post
    iframe
    iexists j+W64 1,v',g,z',vs',gs,zs'; iframe
    ipureintro
    rw [show (j+W64 1).toNat = j.toNat+1 by word]
    refine ⟨by word,nv',?_,?_⟩
    · have red : natValue vs' = natValue gs % N := by
        rw [eq,Int.add_comm,Int.mul_comm]
        unfold N
        rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (natValue_nonneg _) lt]
      rw [red,vg,vf,vv,twov,lucasTerm.next]
    intro i hi
    by_cases e : i = j.toNat
    · rw [e,← vv]; omega
    exact prev i (by omega)
  rw [decide_eq_false more,ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto
  iapply HΦ; iframe; ipureintro
  refine ⟨_,ha,Or.inr (Or.inr ⟨hit,iff_of_false (by decide) ?_⟩)⟩
  rintro (h | ⟨k,hk,zero⟩)
  · exact first h
  rw [← re] at hk
  exact prev k (by word) zero

theorem wp_lucas
    (jac : ∀ f g, jacobiArgs (GF := GF) (hG := hG) f g)
    (root : magnitudeRoot (GF := GF) (hG := hG))
    (mul : magnitudeMul (GF := GF) (hG := hG))
    (mulBuf : magnitudeMulBacking (GF := GF) (hG := hG))
    (sqr : magnitudeSqr (GF := GF) (hG := hG))
    (div : magnitudeDiv (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (lsh : nat.lsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (bitLen : nat.bitLen.spec (GF := GF) (hG := hG))
    (bit : nat.bit.spec (GF := GF) (hG := hG))
    (set : nat.setWord.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (n : GoSlice) (ns : List w64)
    (nn : natNormalized ns) (large : 5 ≤ natValue ns) (odd : natValue ns % 2 = 1)
    (safe : lucasSafe (natValue ns)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗ n ↦* ns ∗
        ownSliceCap w64 n (DFrac.own 1) }}
      (App (Val (n @!! nat.ty @!! go!"probablyPrimeLucas")) (Val #p))
    {{ (result : Bool), RET #result; ownStack p sn ∗ n ↦* ns ∗
      ownSliceCap w64 n (DFrac.own 1) ∗ ⌜lucasResult (natValue ns) result⌝ }} :=
  wp_lucasFor (P := fun _ => True) (by simp)
    (fun f g p q x y h _ => jac f g p q x y h)
    (fun p sn z x zs xs dx ax nx _ => root p sn z x zs xs dx ax nx)
    (fun p sn z x y zs xs ys dx dy ax ay _ _ => mul p sn z x y zs xs ys dx dy ax ay)
    (fun p sn z x y zs xs a => mulBuf p sn z x y zs xs [a])
    (fun p sn z x zs xs dx ax _ _ => sqr p sn z x zs xs dx ax)
    (magnitudeDiv.unrestricted div) cmp add sub rsh lsh trailing bitLen bit set
    p sn n ns nn large odd safe trivial

end Perennial.math.big
