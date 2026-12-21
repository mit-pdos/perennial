/- Jacobi's two sign changes and Euclidean reduction. -/
module

public import Perennial.Proof.math.big.JacobiSymbol
public import Perennial.Proof.math.big.PowerSign
public import Perennial.Proof.math.big.FixedArgument
public import Perennial.Spec.math.big.Int__Rsh

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem low_word_mod_four (a : w64) (l : List w64) :
    natValue (a::l) % 4 = uint.Z (a &&& W64 3) := by
  have h := mask_word a (W64 2) (by decide)
  change uint.Z (a &&& W64 3) = uint.Z a % 4 at h
  rw [h,natValue]; omega

theorem low_word_mod_eight (a : w64) (l : List w64) :
    natValue (a::l) % 8 = uint.Z (a &&& W64 7) := by
  have h := mask_word a (W64 3) (by decide)
  change uint.Z (a &&& W64 7) = uint.Z a % 8 at h
  rw [h,natValue]; omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

omit package_sem in
theorem read_low (p : Loc) (x : Int) (ne : x ≠ 0) :
    (ownInt p x : IProp GF) ⊢ ∃ (a : Int') (w : w64) (ws : List w64),
      p ↦ a ∗ a.abs' ↦* (w::ws) ∗ (p ↦ a ∗ a.abs' ↦* (w::ws) -∗ ownInt p x) ∗
      ⌜natValue (w::ws) = (x.natAbs : Int) ∧ 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z a.abs'.len⌝ := by
  unfold ownInt
  iintro ⟨%a,%xs,Hp,Hx,Hxc,%hx⟩
  have eq := power_magnitude hx.1
  have he : xs ≠ [] := by intro he; rw [he,natValue] at eq; omega
  obtain ⟨w,ws,rfl⟩ := List.exists_cons_of_ne_nil he
  ihave %hl := ownSlice_len $$ Hx
  iexists a,w,ws; iframe Hp Hx
  isplitl
  · iintro ⟨Hp,Hx⟩; iexists a,(w::ws); iframe; ipureintro; exact hx
  ipureintro; exact ⟨eq,by simp at hl; word⟩

omit package_sem in
theorem argument.low (f : SliceArg) (p : Loc) (x : Int) (ne : x ≠ 0) :
    (argument f p x : IProp GF) ⊢ ∃ (a : Int') (w : w64) (ws : List w64),
      p ↦ a ∗ a.abs' ↦* (w::ws) ∗ (p ↦ a ∗ a.abs' ↦* (w::ws) -∗ argument f p x) ∗
      ⌜natValue (w::ws) = (x.natAbs : Int) ∧ 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z a.abs'.len⌝ := by
  rcases f with _ | ⟨s,ws⟩
  · exact read_low p x ne
  simp only [argument]
  iintro ⟨Hp,Hs,Hc,%h⟩
  have he : ws ≠ [] := by intro he; rw [he,natValue] at h; omega
  obtain ⟨w,ws,rfl⟩ := List.exists_cons_of_ne_nil he
  ihave %hl := ownSlice_len $$ Hs
  iexists Int'.mk false s,w,ws; iframe Hp Hs
  isplitl
  · iintro ⟨Hp,Hs⟩; iframe; ipureintro; exact h
  ipureintro; exact ⟨by omega,by simp at hl; word⟩

theorem wp_copy_argument (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (copy : nat.set.spec (GF := GF) (hG := hG)) (f : SliceArg) (p q : Loc) (z x : Int) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p z ∗ argument f q x }}
      (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Set")) (Val #q))
    {{ RET #p; ownInt p x ∗ argument f q x }} := by
  iintro %Φ ⟨#Hpkg, Hp, Hq⟩ HΦ
  ihave %hne := argument.ne f p q z x $$ [$Hp $Hq]
  rcases f with _ | ⟨s,ws⟩
  · have call := set p q z x
    simp only [hne, ↓reduceIte] at call
    simp only [argument]
    wp_apply call $$ [$Hq $Hp] as ⟨Hp,Hq⟩
    iapply HΦ; iframe
  wp_apply wp_set_argument copy s ws p q z x hne $$ [$Hp $Hq] as ⟨Hp,Hq⟩
  iapply HΦ; iframe

abbrev signedMod : Prop :=
  ∀ (p q r : Loc) (x y : Int), y ≠ 0 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mod")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x % y) ∗ keptInputs p q r x y }}

abbrev jacobiArgs (f g : SliceArg) : Prop :=
  ∀ (p q : Loc) (x y : Int), y % 2 = 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ argument f p x ∗ argument g q y }}
      (App (App (Val (@! Jacobi)) (Val #p)) (Val #q))
    {{ RET #(W64 (jacobiSymbol x y)); argument f p x ∗ argument g q y }}

abbrev jacobi : Prop :=
  ∀ (p q : Loc) (x y : Int), y % 2 = 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ ownInt p x ∗ ownInt q y }}
      (App (App (Val (@! Jacobi)) (Val #p)) (Val #q))
    {{ RET #(W64 (jacobiSymbol x y)); ownInt p x ∗ ownInt q y }}

abbrev signedModFor (P : Int → Prop) : Prop :=
  ∀ (p q r : Loc) (x y : Int), y ≠ 0 → P y.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ binaryInputs p q r x y }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Mod")) (Val #q)) (Val #r))
    {{ RET #p; ownInt p (x % y) ∗ keptInputs p q r x y }}

abbrev jacobiArgsFor (P : Int → Prop) (f g : SliceArg) : Prop :=
  ∀ (p q : Loc) (x y : Int), y % 2 = 1 → P y.natAbs →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ argument f p x ∗ argument g q y }}
      (App (App (Val (@! Jacobi)) (Val #p)) (Val #q))
    {{ RET #(W64 (jacobiSymbol x y)); argument f p x ∗ argument g q y }}

set_option maxHeartbeats 5000000 in
theorem wp_jacobiArgsFor {P : Int → Prop}
    (down : ∀ x y, x ≤ y → P y → P x)
    (copy : nat.set.spec (GF := GF) (hG := hG))
    (mod : signedModFor (GF := GF) (hG := hG) P)
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG)) :
    ∀ f g, jacobiArgsFor (GF := GF) (hG := hG) P f g := fun f g p q x y odd size => by
  wp_start as ⟨Hp,Hq⟩
  icases argument.low g q y (by omega) $$ Hq with ⟨%u,%d,%ds,Hq,Hds,Hback,%hd⟩
  wp_auto
  rw [decide_eq_false (show u.abs'.len ≠ W64 0 by word)]
  wp_auto
  rw [ite_eq_left hd.2]
  wp_apply wp_load_slice_index u.abs' (sint.Z (W64 0)) (d::ds) (DFrac.own 1) d hd.2.1
    $$ [Hds] as Hds
  · iframe; ipureintro; rfl
  have bit := low_word_mod_two d ds
  rw [decide_eq_false (show d &&& W64 1 ≠ W64 0 by word)]
  ihave Hq := Hback $$ [$Hq $Hds]
  wp_auto
  ihave Ha := ownInt_zero a_ptr $$ a
  ihave Hb := ownInt_zero b_ptr $$ b
  ihave Hc := ownInt_zero c_ptr $$ c
  wp_apply wp_copy_argument set copy f a_ptr p 0 x $$ [$Ha $Hp] as ⟨Ha,Hp⟩
  wp_apply wp_copy_argument set copy g b_ptr q 0 y $$ [$Hb $Hq] as ⟨Hb,Hq⟩
  iunfold ownInt at Hb
  icases Hb with ⟨%v,%ys,Hb,Hy,Hyc,%hy⟩
  have vy := power_magnitude hy.1
  have neg := negative_iff _ _ _ hy.1 (by intro; omega)
  wp_auto
  let start : Int := if y < 0 ∧ x < 0 then -1 else 1
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ownInt a_ptr x ∗
    ownInt b_ptr y.natAbs ∗ j_ptr ↦ W64 start))) $$ [Ha Hb Hy Hyc j]
  · rw [neg]
    wp_if_destruct
    · icases read_int a_ptr x $$ Ha with ⟨%a,Ha,Hret,%ha⟩
      wp_auto
      rw [ha]
      have hn := Hif
      wp_if_destruct
      all_goals
        ihave Ha := Hret $$ Ha
        simp [start,hn,Hif]
        iframe Ha j
        unfold ownInt; iexists _,ys; iframe; ipureintro
        exact ⟨vy.symm,hy.2.1,fun _ => rfl⟩
    simp [start,Hif]
    iframe Ha j
    unfold ownInt; iexists v,ys; iframe; ipureintro
    rw [show (y.natAbs : Int) = y by omega]
    exact hy
  iintro %ret ⟨%hr,Ha,Hb,j⟩
  subst ret
  wp_auto
  icases big_of_init $$ Hpkg with ⟨⟨%s, %one, -, #Hw, #Hone, #Hptr⟩, -⟩
  ihave HI : (∃ (a b c j : Int), "Ha" ∷ ownInt a_ptr a ∗ "Hb" ∷ ownInt b_ptr b ∗
      "Hc" ∷ ownInt c_ptr c ∗ "j" ∷ j_ptr ↦ W64 j ∗
      "%hi" ∷ ⌜0 < b ∧ b % 2 = 1 ∧ P b ∧ jacobiSymbol x y = j * jacobiPositive a b⌝ : IProp GF)
      $$ [Ha Hb Hc j]
  · iexists x,(y.natAbs : Int),(0 : Int),start
    iframe; ipureintro; exact ⟨by omega,by omega,size,rfl⟩
  wp_for HI
  wp_apply wp_cmp_one cmp b_ptr one b s (by omega) $$ [$Hb $Hptr $Hw] as Hb
  wp_if_destruct
  · have he : b = 1 := by
      by_cases he : 1 < b
      · rw [Int.sign_eq_one_of_pos (by omega)] at Hif; contradiction
      omega
    rw [hi.2.2.2,he,jacobiPositive,ite_eq_left rfl,Int.mul_one]
    wp_for_post
    iapply HΦ; iframe
  have hb : 1 < b := by
    have ne : b ≠ 1 := by intro he; rw [he,Int.sub_self,Int.sign_zero] at Hif; contradiction
    omega
  iunfold ownInt at Ha
  icases Ha with ⟨%va,%as1,Ha,Has,Hac,%ha⟩
  ihave %la := ownSlice_len $$ Has
  wp_auto
  wp_if_destruct
  · have he := List.eq_nil_of_length_eq_zero (show as1.length = 0 by word)
    have hz : a = 0 := by simpa [he,natValue] using ha.1
    rw [hi.2.2.2,jacobi_multiple a b hb (by simp [hz]),Int.mul_zero]
    wp_for_post
    iapply HΦ; iframe
  ihave Ha : ownInt a_ptr a $$ [Ha Has Hac]
  · unfold ownInt; iexists va,as1; iframe; ipureintro; exact ha
  ihave %ab := ownInt_ne a_ptr b_ptr _ _ $$ [$Ha $Hb]
  have call := mod a_ptr a_ptr b_ptr a b (by omega) (by rw [show (b.natAbs : Int) = b by omega]; exact hi.2.2.1)
  simp only [binaryInputs,keptInputs,ab,or_self,true_or,↓reduceIte] at call
  wp_apply call $$ [$Ha $Hb] as ⟨Ha,-,Hb⟩
  iunfold ownInt at Ha
  icases Ha with ⟨%vr,%rs,Ha,Hrs,Hrc,%hr⟩
  ihave %lr := ownSlice_len $$ Hrs
  have vrv := power_magnitude hr.1
  have nonneg := Int.emod_nonneg a (show b ≠ 0 by omega)
  have eq : natValue rs = a%b := by omega
  wp_auto
  wp_if_destruct
  · have he := List.eq_nil_of_length_eq_zero (show rs.length = 0 by word)
    have hz : a%b = 0 := by rw [← eq,he,natValue]
    rw [hi.2.2.2,jacobi_multiple a b hb hz,Int.mul_zero]
    wp_for_post
    iapply HΦ; iframe
  have pr : 0 < a%b := by
    rw [← eq]; apply natValue_pos _ _ hr.2.1
    intro he; simp [he] at lr; word
  wp_method_call
  wp_auto
  wp_apply trailing vr.abs' rs (DFrac.own 1) hr.2.1 $$ [$Hrs] as %k ⟨Hrs,%hk⟩
  rw [eq] at hk
  ihave Ha : ownInt a_ptr (a%b) $$ [Ha Hrs Hrc]
  · unfold ownInt; iexists vr,rs; iframe; ipureintro; exact hr
  icases read_low b_ptr b (by omega) $$ Hb with ⟨%vb,%w,%bs,Hb,Hbs,Hbr,%hbs⟩
  have blo : natValue (w::bs) = b := by omega
  let factor := jacobiTwo b (a%b).trailingZeros
  have mask := mask_word k (W64 1) (by decide)
  change uint.Z (k &&& W64 1) = uint.Z k % 2 at mask
  have oddk : k &&& W64 1 ≠ W64 0 ↔ (a%b).trailingZeros % 2 = 1 := by word
  have lo8 := low_word_mod_eight w bs
  rw [blo] at lo8
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ j_ptr ↦ W64 (j*factor) ∗
    b_ptr ↦ vb ∗ vb.abs' ↦* (w::bs)))) $$ [j Hb Hbs]
  · wp_if_destruct
    · have hf : factor = 1 := by
        unfold factor jacobiTwo; rw [ite_eq_right (fun h => oddk.mpr h.1 Hif)]
      rw [hf,Int.mul_one]; iframe
    have ho := oddk.mp Hif
    rw [ite_eq_left hbs.2]
    wp_apply wp_load_slice_index vb.abs' (sint.Z (W64 0)) (w::bs) (DFrac.own 1) w hbs.2.1
      $$ [Hbs] as Hbs
    · iframe; ipureintro; rfl
    wp_if_destruct
    · have hf : factor = -1 := by
        unfold factor jacobiTwo; rw [ite_eq_left ⟨ho,.inl (by word)⟩]
      rw [hf,Int.mul_neg,Int.mul_one, show W64 (-j) = -W64 j by word]
      iframe
    wp_if_destruct
    · have hf : factor = -1 := by
        unfold factor jacobiTwo; rw [ite_eq_left ⟨ho,.inr (by word)⟩]
      rw [hf,Int.mul_neg,Int.mul_one, show W64 (-j) = -W64 j by word]
      iframe
    have hf : factor = 1 := by
      unfold factor jacobiTwo; rw [ite_eq_right (by word)]
    rw [hf,Int.mul_one]; iframe
  iintro %ret ⟨%hex,j,Hb,Hbs⟩
  subst ret
  wp_auto
  ihave %ca' := ownInt_ne c_ptr a_ptr _ _ $$ [$Hc $Ha]
  have shift := rsh c_ptr a_ptr c (a%b) k
  simp only [ca',↓reduceIte] at shift
  rw [show k.toNat = (a%b).trailingZeros by word] at shift
  wp_apply shift $$ [$Ha $Hc] as ⟨Hc,Ha⟩
  let t := oddPart (a%b)
  have ht := oddPart_bounds _ pr
  icases read_low c_ptr ((a%b) >>> (a%b).trailingZeros) (by exact Int.ne_of_gt ht.1) $$ Hc with ⟨%vc,%f,%cs,Hc,Hcs,Hcr,%hcs⟩
  have clo : natValue (f::cs) = t := by unfold t oddPart; unfold oddPart at ht; omega
  have lo4 := low_word_mod_four w bs
  have lc4 := low_word_mod_four f cs
  rw [blo] at lo4
  rw [clo] at lc4
  rw [ite_eq_left hbs.2]
  wp_apply wp_load_slice_index vb.abs' (sint.Z (W64 0)) (w::bs) (DFrac.own 1) w hbs.2.1
    $$ [Hbs] as Hbs
  · iframe; ipureintro; rfl
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
    j_ptr ↦ W64 (j*factor*reciprocity b t) ∗ c_ptr ↦ vc ∗ vc.abs' ↦* (f::cs)))) $$ [j Hc Hcs]
  · wp_if_destruct
    · rw [ite_eq_left hcs.2]
      wp_apply wp_load_slice_index vc.abs' (sint.Z (W64 0)) (f::cs) (DFrac.own 1) f hcs.2.1
        $$ [Hcs] as Hcs
      · iframe; ipureintro; rfl
      wp_if_destruct
      · unfold reciprocity
        rw [ite_eq_left (by word), Int.mul_neg,Int.mul_one,show W64 (-(j*factor)) = -W64 (j*factor) by word]
        iframe
      unfold reciprocity
      rw [ite_eq_right (by word), Int.mul_one]; iframe
    unfold reciprocity
    rw [ite_eq_right (by word), Int.mul_one]; iframe
  iintro %ret ⟨%hex,j,Hc,Hcs⟩
  subst ret
  ihave Hc := Hcr $$ [$Hc $Hcs]
  ihave Hb := Hbr $$ [$Hb $Hbs]
  wp_auto
  ihave %bc := ownInt_ne b_ptr c_ptr _ _ $$ [$Hb $Hc]
  have assign := set a_ptr b_ptr (a%b) b
  have swap := set b_ptr c_ptr b ((a%b) >>> (a%b).trailingZeros)
  simp only [ab,bc,↓reduceIte] at assign swap
  wp_apply assign $$ [$Hb $Ha] as ⟨Ha,Hb⟩
  wp_apply swap $$ [$Hc $Hb] as ⟨Hb,Hc⟩
  wp_for_post
  iframe
  iexists b,t,t,(j * factor * reciprocity b t)
  unfold t oddPart
  iframe
  ipureintro
  exact ⟨ht.1,ht.2.2,down _ _ (Int.le_trans ht.2.1
    (Int.le_of_lt (Int.emod_lt_of_pos a (by omega)))) hi.2.2.1,hi.2.2.2.trans (jacobi_reduction a b j hb (by omega))⟩


theorem wp_jacobiArgs
    (copy : nat.set.spec (GF := GF) (hG := hG))
    (mod : signedMod (GF := GF) (hG := hG))
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG)) :
    ∀ f g, jacobiArgs (GF := GF) (hG := hG) f g :=
  fun f g p q x y odd =>
    wp_jacobiArgsFor (P := fun _ => True) (by simp) copy (fun p q r x y h _ => mod p q r x y h)
      set cmp rsh trailing f g p q x y odd trivial

theorem wp_jacobi
    (copy : nat.set.spec (GF := GF) (hG := hG))
    (mod : signedMod (GF := GF) (hG := hG))
    (set : math.big.Int.Set.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (rsh : math.big.Int.Rsh.spec (GF := GF) (hG := hG))
    (trailing : nat.trailingZeroBits.spec (GF := GF) (hG := hG)) :
    jacobi (GF := GF) (hG := hG) :=
  wp_jacobiArgs copy mod set cmp rsh trailing none none

end Perennial.math.big
