/- Miller-Rabin using the powers, squarings and reductions computed by math/big. -/
module

public import Perennial.Proof.math.big.PrimeState
public import Perennial.Proof.math.big.MillerState
public import Perennial.Proof.math.big.MagnitudePower
public import Perennial.Spec.math.big.nat__random
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.rand.NewSource
public import Perennial.Spec.math.rand.New

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev millerRabinFor (P : Int → Prop) : Prop :=
  ∀ (p : Loc) (sn : w64) (n : GoSlice) (ns : List w64) (dn : DFrac) (reps : w64) (force : Bool),
    natNormalized ns → 3 < natValue ns → natValue ns % 2 = 1 → P (natValue ns) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗ n ↦*{dn} ns }}
      (App (App (App (Val (n @!! nat.ty @!! go!"probablyPrimeMillerRabin")) (Val #p))
        (Val #reps)) (Val #force))
    {{ (result : Bool), RET #result; ownStack p sn ∗ n ↦*{dn} ns ∗
      ⌜millerResult (natValue ns) force (sint.nat reps) result⌝ }}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem wp_millerRabinFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (power : magnitudePowerFor (GF := GF) (hG := hG) P)
    (sqr : binarySqr (GF := GF) (hG := hG) P)
    (div : magnitudeDivFor (GF := GF) (hG := hG) P)
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (bitLen : nat.bitLen.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (newSource : math.rand.NewSource.spec (GF := GF) (hG := hG))
    (newRand : math.rand.New.spec (GF := GF) (hG := hG))
    (random : nat.random.spec (GF := GF) (hG := hG)) :
    millerRabinFor (GF := GF) (hG := hG) P := fun p sn n ns dn reps force nn large odd size => by
  wp_start as ⟨Hp,Hn⟩
  icases all_of_init $$ Hpkg with ⟨⟨⟨%one, %ptr, #Hone, #Ho, -⟩,-⟩,%two,%ed,%es,#Htwo,#Ht,-⟩
  ihave %present := stack_present p sn $$ Hp
  ihave %ln := ownSlice_len $$ Hn
  have ne : ns ≠ [] := by intro he; rw [he,natValue] at large; omega
  obtain ⟨d,ds,rfl⟩ := List.exists_cons_of_ne_nil ne
  let N := natValue (d::ds)
  have onev : natValue [W64 1] = 1 := rfl
  have twov : natValue [W64 2] = 2 := rfl
  wp_auto
  have minusOne := sub slice.nil n one [] (d::ds) [W64 1] (some dn) (some DFrac.discard)
    (by simp [sameInput]) (by simp [sameInput]) nn (by simp [natNormalized]) (by omega)
  simp only [operand] at minusOne
  wp_apply minusOne $$ [Hn] as %u ⟨%us,Hu,Huc,-,Hn,-,%nu,%vu⟩
  · iframe Hn Ho; isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  rw [onev] at vu
  wp_method_call
  wp_auto
  wp_apply trailing u us (DFrac.own 1) nu $$ [$Hu] as %k ⟨Hu,%hk⟩
  rw [vu] at hk
  have ke : k.toNat = (N-1).trailingZeros := by unfold N; word
  have kp : 0 < k.toNat := by
    have h := (oddPart_bounds (N-1) (by unfold N; omega)).2.2
    rw [ke]
    by_cases hz : (N-1).trailingZeros = 0
    · unfold oddPart at h; rw [hz,Int.shiftRight_zero] at h; unfold N at h; omega
    omega
  have shift := rsh slice.nil u [] us (some (DFrac.own 1)) k (by simp [sameInput]) nu
  simp only [operand] at shift
  wp_apply shift $$ [Hu] as %q ⟨%qs,Hq,Hqc,-,Hu,%nq,%vq⟩
  · iframe Hu; isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  have qval : natValue qs = oddPart (N-1) := by
    rw [vq,vu,ke,oddPart,Int.shiftRight_eq_div_pow]; push_cast; rfl
  have minusTwo := sub slice.nil u two [] us [W64 2] (some (DFrac.own 1)) (some DFrac.discard)
    (by simp [sameInput]) (by simp [sameInput]) nu (by simp [natNormalized]) (by omega)
  simp only [operand] at minusTwo
  wp_apply minusTwo $$ [Hu] as %v ⟨%vs,Hv,Hvc,-,Hu,-,%nv,%vv⟩
  · iframe Hu Ht; isplitr
    · iapply ownSlice_nil
    iapply ownSliceCap_nil
  have vval : natValue vs = N-3 := by unfold N; omega
  rw [ite_eq_left (by simp at ln; word)]
  wp_apply wp_load_slice_index n (sint.Z (W64 0)) (d::ds) dn d (by decide) $$ [Hn] as Hn
  · iframe; ipureintro; rfl
  wp_apply newSource d as %source ⟨%loc,%hsource,Hrng⟩
  wp_apply newRand source as %rand ⟨%rv,Hrand,%hrv⟩


  ihave Hr : math.rand.ownLocalRand rand $$ [Hrand Hrng]
  · unfold math.rand.ownLocalRand; iexists rv,loc; iframe; ipureintro; exact hrv.trans hsource
  ihave %lv := ownSlice_len $$ Hv
  have vl : 0 < sint.Z v.len := by
    have ne : vs ≠ [] := by rintro he; rw [he,natValue] at vv; omega
    have := List.length_pos_iff.mpr ne
    word
  wp_method_call
  wp_auto
  wp_apply bitLen v vs (DFrac.own 1) nv $$ [$Hv] as %bits ⟨Hv,%hb⟩
  have bl : 0 ≤ sint.Z bits := by rw [hb]; split <;> omega
  let count := sint.nat reps
  ihave HI : (∃ (i : w64) (a b c : GoSlice) (as1 bs cs : List w64),
    "i" ∷ i_ptr ↦ i ∗ "x" ∷ x_ptr ↦ a ∗ "y" ∷ y_ptr ↦ b ∗ "quotient" ∷ quotient_ptr ↦ c ∗
    "Ha" ∷ a ↦* as1 ∗ "Hac" ∷ ownSliceCap w64 a (DFrac.own 1) ∗
    "Hb" ∷ b ↦* bs ∗ "Hbc" ∷ ownSliceCap w64 b (DFrac.own 1) ∗
    "Hc" ∷ c ↦* cs ∗ "Hcc" ∷ ownSliceCap w64 c (DFrac.own 1) ∗
    "%hi" ∷ ⌜0 ≤ sint.Z i ∧ i.toNat ≤ count ∧ passedRounds N force count i.toNat⌝ : IProp GF)
      $$ [i x y quotient]
  · iexists W64 0,slice.nil,slice.nil,slice.nil,([] : List w64),([] : List w64),([] : List w64)
    iframe
    isplitr; · iapply ownSlice_nil
    isplitr; · iapply ownSliceCap_nil
    isplitr; · iapply ownSlice_nil
    isplitr; · iapply ownSliceCap_nil
    isplitr; · iapply ownSlice_nil
    isplitr; · iapply ownSliceCap_nil
    ipureintro; exact ⟨by decide,Nat.zero_le _,fun j hj => by change j < 0 at hj; omega⟩
  wp_for HI
  by_cases more : sint.Z i < sint.Z reps
  · rw [decide_eq_true more,ite_eq_left rfl]
    wp_auto
    have ic : i.toNat < count := by unfold count; word
    have last : i = reps-W64 1 ↔ i.toNat+1 = count := by unfold count; word
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ math.rand.ownLocalRand rand ∗
        v ↦* vs ∗ force2_ptr ↦ force ∗ rand_ptr ↦ rand ∗ nm3_ptr ↦ v ∗ nm3Len_ptr ↦ bits ∗
        ∃ (x : GoSlice) (xs : List w64), x_ptr ↦ x ∗ x ↦* xs ∗ ownSliceCap w64 x (DFrac.own 1) ∗
          ⌜natNormalized xs ∧ millerBase N force count i.toNat (natValue xs)⌝)))
      $$ [Hr Hv x Ha Hac force2 rand nm3 nm3Len]
    · wp_bind (If _ _ (Val #false))
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (i.toNat+1 = count ∧ force = true))⌝ ∗
        force2_ptr ↦ force))) $$ [force2]
      · wp_if_destruct
        · simp only [last.mp rfl,true_and]
          iframe; ipureintro; rfl
        rw [decide_eq_false (show ¬(i.toNat+1 = count ∧ force = true) from fun h => Hif (last.mpr h.1))]
        iframe; ipureintro; rfl
      iintro %ret ⟨%hr,force2⟩
      subst ret
      wp_if_destruct
      · wp_method_call
        wp_auto
        have copy := set a as1 two [W64 2] (some DFrac.discard) (by simp [sameInput]) a rfl rfl
        simp only [operand] at copy
        wp_apply copy $$ [$Ha $Hac $Ht] as %w ⟨Ha,Hac,-,-⟩
        iframe Hr Hv force2 rand nm3 nm3Len
        isplitr; · ipureintro; rfl
        iexists w,[W64 2]; iframe
        ipureintro; rw [twov]; exact ⟨by simp [natNormalized],by decide,by unfold N; omega,fun _ _ => rfl⟩
      wp_method_call
      wp_auto
      wp_apply random a v vs (DFrac.own 1) rand bits vl bl $$ [Hr Hv Ha Hac] as
        %w ⟨Hr,Hv,%rs,Hr1,Hrc,%nr,%lt⟩
      · iframe Hr Hv
        split
        · ipureintro; trivial
        iexists as1; iframe
      wp_method_call
      wp_auto
      have plus := add w w two rs rs [W64 2] none (some DFrac.discard) (by simp [sameInput])
        (by simp [sameInput]) nr (by simp [natNormalized]) w rfl rfl
      simp only [operand] at plus
      wp_apply plus $$ [$Hr1 $Hrc $Ht] as %z ⟨%zs,Ha,Hac,-,-,-,%nz,%vz⟩
      iframe Hr Hv force2 rand nm3 nm3Len
      isplitr; · ipureintro; rfl
      iexists z,zs; iframe
      ipureintro
      have := natValue_nonneg rs
      exact ⟨nz,by omega,by omega,fun he hf => False.elim (Hif ⟨he,hf⟩)⟩
    iintro %ret ⟨%hr,Hr,Hv,force2,rand,nm3,nm3Len,%z,%zs,x,Ha,Hac,%nz,%base⟩
    subst ret
    wp_auto
    wp_method_call
    wp_auto
    have call := power p sn b z q n bs zs qs (d::ds) (DFrac.own 1) (DFrac.own 1)
      dn false nz nq nn
      ⟨down _ _ (by have := base.2.1; unfold N at *; omega) size,size,by intro; omega⟩
    simp only [optionalStack,present,↓reduceIte] at call
    wp_apply call $$ [Hp Hb Hbc Ha Hac Hq Hqc Hn] as %a0
      ⟨%as0,Hp,Hb,Hbc,Ha,Hac,Hq,Hqc,Hn,%nb,%val⟩
    · iframe; unfold powerBuffer; ileft; iframe
    have initial : natValue as0 = millerValue N (natValue zs) 0 := by
      rw [val,qval,millerValue_zero]
    wp_method_call
    wp_auto
    wp_apply cmp a0 one as0 [W64 1] (DFrac.own 1) DFrac.discard (fun _ => nb)
      (by simp [natNormalized]) $$ [$Hb $Ho] as ⟨Hb,-⟩
    rw [onev]
    wp_if_destruct
    · have pass : strongPass N (natValue zs) := .inl (initial.symm.trans (compare_equal.mp Hif))
      wp_for_post; iframe
      iexists i+W64 1,z,a0,c,zs,as0,cs
      iframe; ipureintro
      rw [show (i+W64 1).toNat = i.toNat+1 by word]
      exact ⟨by word,by omega,passedRounds.next hi.2.2 base pass⟩
    have first : millerValue N (natValue zs) 0 ≠ 1 := by
      rw [← initial]; exact mt compare_equal.mpr Hif
    wp_method_call
    wp_auto
    wp_apply cmp a0 u as0 us (DFrac.own 1) (DFrac.own 1) (fun _ => nb) (fun _ => nu)
      $$ [$Hb $Hu] as ⟨Hb,Hu⟩
    rw [vu]
    wp_if_destruct
    · have pass : strongPass N (natValue zs) :=
        .inr ⟨0,ke ▸ kp,initial.symm.trans (compare_equal.mp Hif)⟩
      wp_for_post; iframe
      iexists i+W64 1,z,a0,c,zs,as0,cs
      iframe; ipureintro
      rw [show (i+W64 1).toNat = i.toNat+1 by word]
      exact ⟨by word,by omega,passedRounds.next hi.2.2 base pass⟩
    have ne0 : millerValue N (natValue zs) 0 ≠ N-1 := by
      rw [← initial]; exact mt compare_equal.mpr Hif
    ihave HJ : (∃ (j : w64) (y q : GoSlice) (ys qs : List w64),
        "j" ∷ j_ptr ↦ j ∗ "y" ∷ y_ptr ↦ y ∗ "quotient" ∷ quotient_ptr ↦ q ∗
        "Hb" ∷ y ↦* ys ∗ "Hbc" ∷ ownSliceCap w64 y (DFrac.own 1) ∗
        "Hc" ∷ q ↦* qs ∗ "Hcc" ∷ ownSliceCap w64 q (DFrac.own 1) ∗
        "%hj" ∷ ⌜natNormalized ys ∧ MillerState N (natValue zs) j.toNat ∧
          natValue ys = millerValue N (natValue zs) (j.toNat-1)⌝ : IProp GF)
        $$ [j y quotient Hb Hbc Hc Hcc]
    · iexists W64 1,a0,c,as0,cs; iframe; ipureintro
      exact ⟨nb,MillerState.start first ne0,initial⟩
    wp_for HJ
    obtain ⟨normY,hj⟩ := hj
    by_cases next : uint.Z j < uint.Z k
    · rw [decide_eq_true next,ite_eq_left rfl]
      wp_auto
      wp_method_call
      wp_auto
      have square := sqr p sn y y ys ys none (by simp [sameInput]) normY
        (by rw [hj.2]; exact down _ _ (Int.le_of_lt (Int.emod_lt_of_pos _ (by omega))) size)
      simp only [magnitudeSqrAt,optionalStack,present,productOperand,↓reduceIte] at square
      wp_apply square $$ [$Hp $Hb $Hbc] as %w ⟨%ww,Hp,Hb,Hbc,-,%nw,%hw⟩
      wp_method_call
      wp_auto
      have frame := division_frame (GF := GF) q w w n qs ww ww (d::ds) none (some dn)
        (by simp [divisionAlias]) (by simp [divisionAlias])
      have reduce := div p sn _ _ _ _ _ _ _ _ nw nn ne size frame
      simp only [optionalStack,present,operand,↓reduceIte] at reduce
      wp_apply reduce $$ [$Hp $Hc $Hcc $Hb $Hbc $Hn] as %c' %y'
        ⟨%cs',%ys',Hp,⟨-,Hn⟩,Hc,Hcc,-,Hb,Hbc,-,%ny,%eq,%lt⟩
      have value : natValue ys' = millerValue N (natValue zs) j.toNat := by
        have red : natValue ys' = natValue ww % N := by
          rw [eq,Int.add_comm,Int.mul_comm]
          unfold N
          rw [Int.add_mul_emod_self_left,Int.emod_eq_of_lt (natValue_nonneg _) lt]
        rw [red,hw,hj.2,← miller_square,Nat.sub_add_cancel hj.1.positive]
      wp_method_call
      wp_auto
      wp_apply cmp y' u ys' us (DFrac.own 1) (DFrac.own 1) (fun _ => ny) (fun _ => nu)
        $$ [$Hb $Hu] as ⟨Hb,Hu⟩
      rw [vu]
      wp_if_destruct
      · have pass : strongPass N (natValue zs) :=
          .inr ⟨j.toNat,by rw [← ke]; word,value.symm.trans (compare_equal.mp Hif)⟩
        wp_for_post
        wp_for_post
        iframe
        iexists i+W64 1,z,y',c',zs,ys',cs'
        iframe; ipureintro
        rw [show (i+W64 1).toNat = i.toNat+1 by word]
        exact ⟨by word,by omega,passedRounds.next hi.2.2 base pass⟩
      have miss : millerValue N (natValue zs) j.toNat ≠ N-1 := by
        rw [← value]; exact mt compare_equal.mpr Hif
      wp_method_call
      wp_auto
      wp_apply cmp y' one ys' [W64 1] (DFrac.own 1) DFrac.discard (fun _ => ny)
        (by simp [natNormalized]) $$ [$Hb $Ho] as ⟨Hb,-⟩
      rw [onev]
      wp_if_destruct
      · have fail := hj.1.reject_one large (value.symm.trans (compare_equal.mp Hif))
        wp_for_post
        wp_for_post
        iapply HΦ; iframe; ipureintro
        exact ⟨i.toNat,ic,hi.2.2,natValue zs,base,fail⟩
      wp_for_post; iframe
      iexists j+W64 1,y',c',ys',cs'
      iframe; ipureintro
      rw [show (j+W64 1).toNat = j.toNat+1 by word]
      exact ⟨ny,hj.1.next miss,value⟩
    rw [decide_eq_false next,ite_eq_right (by decide),ite_eq_right (by decide)]
    have fail := hj.1.reject_end (by rw [← ke]; word)
    wp_auto
    wp_for_post
    iapply HΦ; iframe; ipureintro
    exact ⟨i.toNat,ic,hi.2.2,natValue zs,base,fail⟩
  rw [decide_eq_false more,ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto
  iapply HΦ; iframe; ipureintro
  have finish : i.toNat = count := by unfold count at *; word
  have doneRounds := hi.2.2
  rw [finish] at doneRounds
  exact doneRounds

theorem wp_millerRabin
    (power : ∀ limit, magnitudePower (GF := GF) (hG := hG) limit)
    (sqr : magnitudeSqr (GF := GF) (hG := hG))
    (div : magnitudeDiv (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (add : nat.add.spec (GF := GF) (hG := hG))
    (sub : nat.sub.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG))
    (bitLen : nat.bitLen.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (newSource : math.rand.NewSource.spec (GF := GF) (hG := hG))
    (newRand : math.rand.New.spec (GF := GF) (hG := hG))
    (random : nat.random.spec (GF := GF) (hG := hG))
    (p : Loc) (sn : w64) (n : GoSlice) (ns : List w64) (dn : DFrac) (reps : w64) (force : Bool)
    (nn : natNormalized ns) (large : 3 < natValue ns) (odd : natValue ns % 2 = 1) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownStack p sn ∗ n ↦*{dn} ns }}
      (App (App (App (Val (n @!! nat.ty @!! go!"probablyPrimeMillerRabin")) (Val #p))
        (Val #reps)) (Val #force))
    {{ (result : Bool), RET #result; ownStack p sn ∗ n ↦*{dn} ns ∗
      ⌜millerResult (natValue ns) force (sint.nat reps) result⌝ }} :=
  wp_millerRabinFor (P := fun _ => True) (by simp)
    (fun p sn s x y m ws xs ys ms dx dy dm slow nx ny nm _ =>
      power ((natValue ms).toNat+1) p sn s x y m ws xs ys ms dx dy dm slow nx ny nm (by omega))
    (fun p sn z x zs xs dx ax _ _ => sqr p sn z x zs xs dx ax)
    (magnitudeDiv.unrestricted div) cmp add sub rsh trailing bitLen set newSource newRand random
    p sn n ns dn reps force nn large odd trivial

end Perennial.math.big
