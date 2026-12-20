/- Verify integer mode of nat.scan over a finite byte scanner. -/
module

public import Perennial.Spec.math.big.maxPow
public import Perennial.Spec.math.big.pow
public import Perennial.Spec.math.big.nat__mulAddWW
public import Perennial.Spec.math.big.nat__norm
public import Perennial.Spec.math.big.nat__rsh
public import Perennial.Proof.math.big.ScanInteger
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.ScanPrefix

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev reverseWords : Prop :=
  ∀ (s : GoSlice) (ws : List w64),
    {{ (s ↦* ws : IProp GF) }}
      (App (Val #(functions slices.Reverse [nat.ty,Word.ty])) (Val #s))
    {{ RET #(); s ↦* ws.reverse }}

omit package_sem in
private theorem digit_eq (p : Loc) (y : w64) {x : w64} :
    (p ↦ x : IProp GF) ⊢ ⌜x = y⌝ -∗ p ↦ y := by
  iintro H %h; subst x; iexact H

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 16384 in
theorem wp_scanMagnitude {allowed : Nat → Prop}
    (maxpow : maxPow.spec (GF := GF) (hG := hG))
    (power : pow.spec (GF := GF) (hG := hG))
    (mulAdd : nat.mulAddWW.spec (GF := GF) (hG := hG))
    (norm : nat.norm.spec (GF := GF) (hG := hG))
    (rsh : nat.rsh.spec (GF := GF) (hG := hG))
    (rev : ∀ b, allowed b → ¬ordinaryRadix b → reverseWords (GF := GF) (hG := hG)) :
    scanMagnitude (GF := GF) (hG := hG) allowed := fun z zs r S bs eof start base hb len okBase => by
  wp_start as ⟨#Heof,#Hr,HS,Hz,Hzc⟩
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #true⌝ ∗ base_ptr ↦ base ∗ fracOk_ptr ↦ false)))
    $$ [base fracOk]
  · unfold validBase at hb
    by_cases zero : base = W64 0
    · rw [decide_eq_true zero]; wp_auto; iframe; ipureintro; rfl
    rw [decide_eq_false zero]; wp_auto
    rw [decide_eq_true (by word)]; wp_auto
    rw [decide_eq_true (by word)]; wp_auto; iframe; ipureintro; rfl
  iintro %ret ⟨%he,base,fracOk⟩; subst ret; wp_auto
  wp_apply wp_readByte r S bs eof start $$ [$Hr $HS] as %c %err Hread
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ r_ptr ↦ interface.ok r ∗
    fracOk_ptr ↦ false ∗ ∃ (b code : w64) (a : DigitRun) (ch : w8) (e : GoInterface),
    b_ptr ↦ b ∗ prefix_ptr ↦ code ∗ count_ptr ↦ W64 a.digits ∗ prev_ptr ↦ prevCode a ∗
    ch_ptr ↦ ch ∗ err_ptr ↦ e ∗ ahead S bs eof (start+a.used) ch e ∗
    ⌜ScanProgress base bs start b code a ∧ a.value = 0 ∧ a.invalid = false⌝)))
    $$ [r fracOk b «prefix» count prev ch err Hread]
  · by_cases auto : base = W64 0
    case neg =>
      rw [decide_eq_false auto]; wp_auto; iframe; isplit; · ipureintro; rfl
      iexists ({} : DigitRun)
      unfold ahead; iframe; ipureintro
      unfold validBase at hb
      refine ⟨ScanProgress.startRun hb 0 ?_ (by word),rfl,rfl⟩
      unfold numberPrefix; rw [ite_eq_left (by word),show sint.nat base = base.toNat by word]; rfl
    rw [decide_eq_true auto]; wp_auto
    icases Hread with (⟨%hg,HS⟩ | ⟨%he,HS⟩)
    rotate_left
    · rw [he.2]; wp_auto; iframe; isplit; · ipureintro; rfl
      iexists ({} : DigitRun)
      iframe
      isplitl [HS]
      · iapply ahead_of_end he.1; iexact HS
      ipureintro; refine ⟨ScanProgress.startRun hb 0 ?_ (by decide),rfl,rfl⟩
      rw [auto,he.1,List.drop_length]; rfl
    rw [hg.2]; wp_auto
    by_cases zero : c = W8 48
    case neg =>
      rw [decide_eq_false zero]; wp_auto; iframe; isplit; · ipureintro; rfl
      iexists ({} : DigitRun)
      iframe; isplitl [HS]
      · iapply ahead_of_get hg.1; iexact HS
      ipureintro; refine ⟨ScanProgress.startRun hb 0 ?_ (by decide),rfl,rfl⟩
      rw [auto,drop_of_get hg.1]; cases bs.drop (start+1)
      · rfl
      rw [numberPrefix,ite_eq_right (by decide)]; simp only [ite_eq_left zero]; rfl
    rw [decide_eq_true zero]; wp_auto
    wp_apply wp_readByte r S bs eof (start+1) $$ [$Hr $HS] as %c' %e Hread

    icases Hread with (⟨%hg',HS⟩ | ⟨%he,HS⟩)
    rotate_left
    · rw [he.2]; wp_auto; iframe; isplit; · ipureintro; rfl
      iexists ({used := 1,digits := 1,initial := false} : DigitRun)
      iframe; isplitl [HS]
      · iapply ahead_of_end he.1; iexact HS
      ipureintro; exact ⟨ScanProgress.loneZero auto (by
        rw [drop_of_get hg.1,zero,he.1,List.drop_length]),rfl,rfl⟩
    rw [hg'.2]; wp_auto
    have split : bs.drop start = W8 48 :: c' :: bs.drop (start+2) := by
      rw [drop_of_get hg.1,zero,drop_of_get hg'.1]
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ fracOk_ptr ↦ false ∗
      ∃ (b code : w64), b_ptr ↦ b ∗ prefix_ptr ↦ code ∗
      ⌜code ≠ W64 0 ∧ 2 ≤ b.toNat ∧ b.toNat ≤ 62 ∧
       numberPrefix (sint.nat base) (bs.drop start) =
        ⟨b.toNat,if code = W64 48 then 1 else 2,code == W64 48⟩⌝))) $$ [b «prefix» fracOk]
    · rw [auto,split,numberPrefix,ite_eq_right (by decide),ite_eq_right (by decide)]
      repeat' wp_if_destruct
      all_goals iframe; ipureintro
      all_goals try decide
      rename_i h1 h2 h3 h4 h5
      simp only [h1,h2,h3,h4,h5,Hif,or_self,↓reduceIte]; decide
    iintro %ret ⟨%he,fracOk,%b,%code,b,pre,%hp⟩; subst ret; wp_auto
    obtain ⟨nz,lo,hi,hp⟩ := hp
    rw [decide_eq_false (show ¬code = W64 0 from nz)]
    wp_auto
    by_cases legacy : code = W64 48
    · rw [decide_eq_true legacy]; wp_auto
      rw [ite_eq_left legacy] at hp
      iframe; isplit; · ipureintro; rfl
      iexists ({used := 1,initial := false} : DigitRun)
      iframe; isplitl [HS]
      · iapply ahead_of_get hg'.1; iexact HS
      ipureintro; exact ⟨ScanProgress.startRun hb 1 hp ⟨lo,hi⟩,rfl,rfl⟩
    rw [decide_eq_false legacy]; wp_auto
    wp_apply wp_readByte r S bs eof (start+2) $$ [$Hr $HS] as %d %e' Hr'
    rw [ite_eq_right legacy] at hp
    iframe; isplit; · ipureintro; rfl
    iexists ({used := 2,initial := false} : DigitRun)
    unfold ahead; iframe; ipureintro; exact ⟨ScanProgress.startRun hb 2 hp ⟨lo,hi⟩,rfl,rfl⟩
  iintro %ret ⟨%he,r,fracOk,%b,%code,%a,%ch,%e,b,pre,count,prev,ch,err,Hread,%ha⟩
  subst ret; wp_auto
  ihave %wz := ownSlice_len $$ Hz
  ihave %cz := ownSliceCap_wf $$ Hzc
  rw [ite_eq_left (by word)]; wp_auto
  icases ownSlice_slice_with_cap (W64 0) (W64 0) z zs ⟨by decide,by decide,wz.2⟩
    $$ [$Hz $Hzc] with ⟨-,Hz,Hzc⟩
  simp only [subslice,show sint.nat (W64 0) = 0 from rfl,List.take_zero,List.drop_zero]
  obtain ⟨progress,az,ai⟩ := ha
  have bounds := progress.bounds
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ b1_ptr ↦ b ∗
    ∃ (n bn : w64), n_ptr ↦ n ∗ bn_ptr ↦ bn ∗ ⌜GroupSize b n bn ∧ (bn = W64 0 → ¬ordinaryRadix b.toNat)⌝))) $$ [b1 n bn]
  · wp_if_destruct
    · iframe; ipureintro; exact ⟨⟨by decide,by decide,by decide,rfl,fun _ => rfl⟩,by unfold ordinaryRadix; decide⟩
    wp_if_destruct
    · iframe; ipureintro; exact ⟨⟨by decide,by decide,by decide,rfl,fun _ => rfl⟩,by unfold ordinaryRadix; decide⟩
    wp_if_destruct
    · iframe; ipureintro; exact ⟨⟨by decide,by decide,by decide,rfl,fun _ => rfl⟩,by unfold ordinaryRadix; decide⟩
    wp_apply maxpow b bounds.1 as %bn %n %h
    iframe; ipureintro
    refine ⟨rfl,GroupSize.ordinary bounds.1 h.1 h.2.1 h.2.2.1,?_⟩
    intro eq
    have := Nat.pow_pos (n := n.toNat) (show 0 < b.toNat by omega)
    have pow := h.2.2.1
    rw [eq] at pow
    exfalso; word
  iintro %ret ⟨%he,b1,%n,%bn,n,bn,%g,%reverseBase⟩; subst ret; wp_auto
  wp_bind (App (App (App (Val doFor) _) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
    b_ptr ↦ b ∗ b1_ptr ↦ b ∗ n_ptr ↦ n ∗ bn_ptr ↦ bn ∗
    ∃ (a : DigitRun) (i di : w64) (s : GoSlice) (ws : List w64) (e : GoInterface),
    count_ptr ↦ W64 a.digits ∗ prev_ptr ↦ prevCode a ∗ invalSep_ptr ↦ a.invalid ∗
    err_ptr ↦ e ∗ S (start+a.used) ∗ i_ptr ↦ i ∗ di_ptr ↦ di ∗ z_ptr ↦ s ∗
    s ↦* ws ∗ ownSliceCap w64 s (DFrac.own 1) ∗
    ⌜ScanProgress base bs start b code a ∧ ScanGroup b n bn i di ws a ∧
      (e = interface.nil ∨ e = interface.ok eof) ∧
      parseMagnitude (sint.nat base) (bs.drop start) = finishDigits b.toNat (code == W64 48) a ∧
      start+a.used ≤ bs.length⌝))) $$ [b b1 base n bn fracOk r count prev invalSep err ch Hread i di z Hz Hzc]
  · ihave HI : (∃ (u : DigitRun) (idx word : w64) (s : GoSlice) (ws : List w64) (c : w8) (e : GoInterface),
      "b" ∷ b_ptr ↦ b ∗ "b1" ∷ b1_ptr ↦ b ∗ "base" ∷ base_ptr ↦ base ∗
      "n" ∷ n_ptr ↦ n ∗ "bn" ∷ bn_ptr ↦ bn ∗ "fracOk" ∷ fracOk_ptr ↦ false ∗
      "r" ∷ r_ptr ↦ interface.ok r ∗ "count" ∷ count_ptr ↦ W64 u.digits ∗
      "prev" ∷ prev_ptr ↦ prevCode u ∗ "invalSep" ∷ invalSep_ptr ↦ u.invalid ∗
      "err" ∷ err_ptr ↦ e ∗ "ch" ∷ ch_ptr ↦ c ∗ "Hread" ∷ ahead S bs eof (start+u.used) c e ∗
      "i" ∷ i_ptr ↦ idx ∗ "di" ∷ di_ptr ↦ word ∗ "z" ∷ z_ptr ↦ s ∗
      "Hz" ∷ s ↦* ws ∗ "Hzc" ∷ ownSliceCap w64 s (DFrac.own 1) ∗
      "%prog" ∷ ⌜ScanProgress base bs start b code u⌝ ∗
      "%grp" ∷ ⌜ScanGroup b n bn idx word ws u⌝ : IProp GF)
        $$ [b b1 base n bn fracOk r count prev invalSep err ch Hread i di z Hz Hzc]
    · iexists a,W64 0,W64 0,slice.slice z w64 (W64 0) (W64 0),[],ch,e
      rw [ai]; iframe; ipureintro
      exact ⟨progress,⟨g.pos,by rw [show (W64 0).toNat = 0 by decide,Nat.pow_zero]; decide,
        fun _ => Nat.zero_le _,fun _ => by simp [natNormalized],by rw [az]; simp [groupValue,natValue,uint.Z]⟩⟩
    wp_for HI
    iunfold ahead at Hread
    icases Hread with (⟨%hg,HS⟩ | ⟨%he,HS⟩)
    rotate_left
    · rw [he.2]; wp_auto
      cleanup_bool_decide
      iframe
      iframe; ipureintro
      exact ⟨prog,grp,.inr rfl,by rw [prog.result,he.1,List.drop_length]; rfl,by omega⟩
    rw [hg.2]; wp_auto
    rw [ite_eq_left (decide_eq_true rfl)]; wp_auto
    wp_bind (If (Val _) _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = #false⌝ ∗ ch_ptr ↦ c ∗ fracOk_ptr ↦ false)))
      $$ [ch fracOk]
    · wp_if_destruct <;> iframe
    iintro %v ⟨%hv,ch,fracOk⟩; subst v; wp_auto

    wp_bind (If (Val _) _ _)
    iapply (wp_wand (Φ := fun v => iprop(⌜v = #(decide (c = W8 95 ∧ base = W64 0))⌝ ∗
      base_ptr ↦ base))) $$ [base]
    · by_cases underscore : c = W8 95
      · rw [decide_eq_true underscore]; wp_auto; iframe; ipureintro; simp [underscore]
      rw [decide_eq_false underscore]; wp_auto; iframe; ipureintro; rw [decide_eq_false (fun h => underscore h.1)]
    iintro %v ⟨%hv,base⟩; subst v; wp_auto
    by_cases sep : c = W8 95 ∧ base = W64 0
    · rw [decide_eq_true sep]; wp_auto
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ invalSep_ptr ↦ u.skip.invalid)))
        $$ [invalSep]
      · cases ia : u.initial <;> cases is : u.separator <;>
          simp only [prevCode,DigitRun.skip,ia,is,Bool.false_eq_true,↓reduceIte,Bool.or_false,Bool.or_true] <;>
          wp_auto <;> iframe <;> ipureintro <;> rfl
      iintro %ret ⟨%he,invalSep⟩; subst ret; wp_auto
      wp_apply wp_readByte r S bs eof (start+u.used+1) $$ [$Hr $HS] as %c' %e' Hread
      wp_for_post
      iframe; iexists u.skip,idx,word,s,ws,c',e'
      rw [show start+u.skip.used = start+u.used+1 by simp [DigitRun.skip,Nat.add_assoc]]
      unfold ahead; iframe; ipureintro; exact ⟨prog.skip hg.1 sep,grp.skip⟩
    rw [decide_eq_false sep]; wp_auto
    let d := W64 (digitCode b.toNat c)
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ d1_ptr ↦ d ∗ ch_ptr ↦ c ∗ b_ptr ↦ b)))
      $$ [d1 ch b]
    · repeat' wp_if_destruct
      all_goals
        try simp only [eq_comm (a := true),decide_eq_true_eq] at *
        iframe
        iapply (digit_eq d1_ptr d) $$ d1
        ipureintro; unfold d digitCode
        repeat' split
        all_goals word
    iintro %ret ⟨%he,d1,ch,b⟩; subst ret; wp_auto

    have de : d.toNat = digitCode b.toNat c := by
      unfold d digitCode
      repeat' split
      all_goals word
    have gt := (List.getElem?_eq_some_iff.mp hg.1).choose
    by_cases bad : b.toNat ≤ d.toNat
    · rw [decide_eq_true (show uint.Z b ≤ uint.Z d by word)]; wp_auto
      wp_apply wp_unreadByte r S bs eof (start+u.used) $$ [$Hr $HS] as HS
      wp_for_post; iframe; ipureintro
      exact ⟨rfl,prog,grp,.inl rfl,prog.stop hg.1 sep (by omega),by omega⟩
    rw [decide_eq_false (show ¬uint.Z b ≤ uint.Z d by word)]; wp_auto
    let u' := u.push b.toNat d.toNat
    have prog' : ScanProgress base bs start b code u' := by
      unfold u'; rw [de]; exact prog.push hg.1 sep (by omega)
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ n_ptr ↦ n ∗ bn_ptr ↦ bn ∗
      ∃ (j t : w64) (v : GoSlice) (vs : List w64), i_ptr ↦ j ∗ di_ptr ↦ t ∗ z_ptr ↦ v ∗
        v ↦* vs ∗ ownSliceCap w64 v (DFrac.own 1) ∗ ⌜ScanGroup b n bn j t vs u'⌝)))
      $$ [i di n bn z Hz Hzc]
    · by_cases full : idx + W64 1 = n
      case neg =>
        rw [decide_eq_false full]; wp_auto; iframe; ipureintro
        exact ⟨rfl,grp.partialStep g d (by omega) full⟩
      rw [decide_eq_true full]; wp_auto
      by_cases packed : bn = W64 0
      · rw [decide_eq_true packed]; wp_auto
        wp_apply wp_slice_literal (V := w64) (t := Word.ty) [word*b+d]
        isplitr; · ipureintro; rfl
        iintro %sl ⟨Hsl,-⟩
        wp_apply wp_slice_append (V := w64) s ws _ [word*b+d] (DFrac.own 1)
          $$ [$Hz $Hzc $Hsl] as %v ⟨Hz,Hzc,-⟩
        iframe; ipureintro
        exact ⟨rfl,grp.flush g d (by omega) full _ (fun _ => rfl) (fun h => False.elim (h packed))⟩
      rw [decide_eq_false packed]; wp_auto
      wp_method_call
      wp_auto
      wp_apply mulAdd s s ws ws none bn (word*b+d) (fun _ => ⟨rfl,rfl⟩) $$ [$Hz $Hzc] as %v ⟨%vs,Hz,Hzc,-,-,%hv⟩
      · simp only [operand]; ipureintro; trivial
      iframe; ipureintro
      exact ⟨rfl,grp.flush g d (by omega) full vs (fun h => False.elim (packed h)) (fun _ => hv)⟩
    iintro %ret ⟨%he,n,bn,%j,%t,%v,%vs,i,di,z,Hz,Hzc,%sg⟩; subst ret; wp_auto
    wp_apply wp_readByte r S bs eof (start+u.used+1) $$ [$Hr $HS] as %c' %e' Hread
    wp_for_post
    iframe; iexists u',j,t,v,vs,c',e'
    rw [show start+u'.used = start+u.used+1 by simp [u',DigitRun.push,Nat.add_assoc],
      show W64 (u'.digits:Int) = W64 (u.digits:Int) + W64 1 by simp only [u',DigitRun.push]; word]
    unfold ahead; iframe; ipureintro; exact ⟨prog',sg⟩
  iintro %ret ⟨%he,b,b1,n,bn,%u,%idx,%word,%s,%ws,%e,count,prev,invalSep,err,HS,i,di,z,Hz,Hzc,%hu⟩
  subst ret; wp_auto
  obtain ⟨pu,gu,et,result,used⟩ := hu
  ihave #Hio : (isPkgInit (PROP := IProp GF) pkg_id.io) $$ []
  · iPkgInit
  ihave HEOF := io.eof_of_init $$ Hio
  iunfold errors.newVar at HEOF
  icases HEOF with ⟨%xeof,#HEOF,-⟩
  ihave %eq := typedPointsto_agree_wand _ _ _ _ _ $$ Heof HEOF
  have ee : eof = ⟨go.GoType.PointerType errors.errorString.ty,#xeof⟩ :=
    GoInterface.ok.inj eq
  icases all_of_init $$ Hpkg with ⟨-,%two,%digits,%sep,-,-,#Hdigits,#Hsep,-⟩
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ err_ptr ↦ interface.nil))) $$ [err]
  · rcases et with rfl|rfl
    · wp_auto; iframe; ipureintro; rfl
    rw [ee]; wp_auto; iframe; ipureintro; rfl
  iintro %ret ⟨%he,err⟩; subst ret; wp_auto

  rw [result]
  let bad := u.invalid || u.separator
  let firstError := if bad then interface.ok sep else interface.nil
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ err_ptr ↦ firstError))) $$ [prev err]
  · have prevEq : (prevCode u = W32 95) ↔ u.separator = true := by
      have := pu.prev
      unfold prevCode; split
      · rw [this (by assumption)]; decide
      split <;> simp_all
    cases inv : u.invalid
    · wp_auto
      cases sp : u.separator
      · rw [decide_eq_false (show ¬prevCode u = W32 95 by rw [prevEq,sp]; decide)]; wp_auto
        simp only [firstError,bad,inv,sp,Bool.false_or,Bool.false_eq_true,↓reduceIte]; iframe
      rw [decide_eq_true (prevEq.mpr sp)]; wp_auto
      simp only [firstError,bad,inv,sp,Bool.false_or,↓reduceIte]; iframe
    wp_auto; simp only [firstError,bad,inv,Bool.true_or,↓reduceIte]; iframe
  iintro %ret ⟨%he,err⟩; subst ret; wp_auto
  have digitsBound := pu.digits
  have zero : W64 (u.digits:Int) = W64 0 ↔ u.digits = 0 := by word
  by_cases lone : code = W64 48 ∧ u.digits = 0
  · rw [decide_eq_true (zero.mpr lone.2)]; wp_auto
    rw [decide_eq_true lone.1]; wp_auto
    ihave %ls := ownSlice_len $$ Hz
    ihave %cs := ownSliceCap_wf $$ Hzc
    rw [ite_eq_left (by word)]; wp_auto
    icases ownSlice_slice_with_cap (W64 0) (W64 0) s ws ⟨by decide,by decide,ls.2⟩
      $$ [$Hz $Hzc] with ⟨-,Hz,Hzc⟩
    simp only [finishDigits,lone.1,lone.2,beq_self_eq_true,Bool.true_and,↓reduceIte]
    iapply HΦ; iframe HS; iexists []
    simp only [subslice,show sint.nat (W64 0) = 0 from rfl,List.take_zero,List.drop_zero]
    iframe; ipureintro
    refine ⟨by simp [natNormalized],(pu.zero lone.2).symm,?_⟩
    cases inv : u.invalid <;> cases sp : u.separator <;> simp [firstError,bad,inv,sp]
  have noLone : ((code == W64 48) && u.digits == 0) = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,Bool.and_eq_true,beq_iff_eq,beq_iff_eq]; exact lone
  simp only [finishDigits,noLone,Bool.false_eq_true,Bool.false_or,↓reduceIte]
  rw [show W64 (b.toNat:Int) = b by word]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ e : GoInterface, err_ptr ↦ e ∗
    ⌜e = interface.nil ↔ ((u.digits != 0) && !u.separator && !u.invalid) = true⌝))) $$ [err pre]
  · by_cases zd : u.digits = 0
    · rw [decide_eq_true (zero.mpr zd)]; wp_auto
      rw [decide_eq_false (fun h => lone ⟨h,zd⟩)]; wp_auto
      iframe; ipureintro; simp [zd]
    rw [decide_eq_false (fun h => zd (zero.mp h))]; wp_auto
    iframe; ipureintro
    cases inv : u.invalid <;> cases sp : u.separator <;> simp [firstError,bad,inv,sp,zd]
  iintro %ret ⟨%he,%error,err,%ok⟩; subst ret; wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ∃ (v : GoSlice) (vs : List w64),
    z_ptr ↦ v ∗ v ↦* vs ∗ ownSliceCap w64 v (DFrac.own 1) ∗
    ⌜natNormalized vs ∧ natValue vs = u.value⌝))) $$ [z Hz Hzc di i n b1]
  · have ib := gu.index
    have nb := g.bound
    by_cases packed : bn = W64 0
    case neg =>
      rw [decide_eq_false packed]; wp_auto
      by_cases more : sint.Z (W64 0) < sint.Z idx
      · rw [decide_eq_true more]; wp_auto
        wp_apply power b idx
        wp_method_call; wp_auto
        have call := mulAdd s s ws ws none (b^sint.nat idx) word (fun _ => ⟨rfl,rfl⟩)
        simp only [operand] at call
        wp_apply call $$ [$Hz $Hzc] as %v ⟨%vs,Hz,Hzc,-,-,%hv⟩
        iframe; ipureintro; exact ⟨rfl,hv.1,hv.2.trans (gu.ordinaryEnd g packed).symm⟩
      rw [decide_eq_false more]; wp_auto; iframe; ipureintro
      have iz : idx.toNat = 0 := by word
      have sz := gu.small
      rw [iz,Nat.pow_zero] at sz
      refine ⟨rfl,gu.normal packed,?_⟩
      rw [gu.value,groupValue,ite_eq_right packed,iz,Int.pow_zero,Int.mul_one,
        show uint.Z word = 0 by word,Int.add_zero]
    rw [decide_eq_true packed]; wp_auto
    let more := sint.Z (W64 0) < sint.Z idx
    let vs := if more then ws ++ [word * b^sint.nat (n-idx)] else ws
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ i_ptr ↦ idx ∗ n_ptr ↦ n ∗
      ∃ v : GoSlice, z_ptr ↦ v ∗ v ↦* vs ∗ ownSliceCap w64 v (DFrac.own 1))))
      $$ [z Hz Hzc di n i b1]
    · unfold vs
      by_cases pos : sint.Z (W64 0) < sint.Z idx
      · rw [decide_eq_true pos,ite_eq_left pos]; wp_auto
        wp_apply power b (n-idx)
        wp_apply wp_slice_literal (V := w64) (t := Word.ty) [word * b^sint.nat (n-idx)]
        isplitr; · ipureintro; rfl
        iintro %sl ⟨Hsl,-⟩
        wp_apply wp_slice_append (V := w64) s ws _ _ (DFrac.own 1)
          $$ [$Hz $Hzc $Hsl] as %v ⟨Hz,Hzc,-⟩
        iframe; ipureintro; rfl
      rw [decide_eq_false pos,ite_eq_right pos]; wp_auto; iframe; ipureintro; rfl
    iintro %ret ⟨%he,i,n,%v,z,Hz,Hzc⟩; subst ret; wp_auto
    rw [result] at okBase
    simp only [finishDigits,noLone,Bool.false_eq_true,↓reduceIte] at okBase
    wp_apply rev _ okBase (reverseBase packed) v vs $$ [$Hz] as Hz
    wp_method_call; wp_auto
    wp_apply wp_norm_owned norm v vs.reverse $$ [$Hz $Hzc] as %t ⟨%ts,Hz,Hzc,%ht⟩
    by_cases pos : sint.Z (W64 0) < sint.Z idx
    case neg =>
      rw [decide_eq_false pos]; wp_auto; iframe; ipureintro
      have iz : idx.toNat = 0 := by word
      have sz := gu.small
      rw [iz,Nat.pow_zero] at sz
      refine ⟨rfl,ht.2.2.1,?_⟩
      rw [gu.value,groupValue,ite_eq_left packed,iz,Int.pow_zero,Int.mul_one,
        show uint.Z word = 0 by word,Int.add_zero,ht.2.2.2]
      unfold vs; rw [ite_eq_right pos]
    rw [decide_eq_true pos]; wp_auto
    rw [ite_eq_right (by word)]; wp_auto
    wp_method_call; wp_auto
    let shift := (n - idx) * BitVec.sdiv (W64 64) n
    have sh : shift.toNat = (n.toNat-idx.toNat)*(64/n.toNat) := by
      have msb : n.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.mpr (by omega)
      have small := Nat.mul_le_mul (show n.toNat-idx.toNat ≤ 64 by omega) (Nat.div_le_self 64 n.toNat)
      simp only [shift,BitVec.toNat_mul,BitVec.sdiv_eq,show (W64 64).msb = false by decide,
        msb,show BitVec.udiv (W64 64) n = W64 64 / n from rfl,BitVec.toNat_udiv,show (W64 64).toNat = 64 by decide,
        show (n-idx).toNat = n.toNat-idx.toNat by word]
      exact Nat.mod_eq_of_lt (by omega)
    have call := rsh t t ts ts none shift (fun _ => ⟨rfl,rfl⟩) ht.2.2.1
    simp only [operand] at call
    wp_apply call $$ [$Hz $Hzc] as %q ⟨%qs,Hz,Hzc,-,-,%hq⟩
    iframe; ipureintro
    refine ⟨rfl,hq.1,?_⟩
    rw [hq.2,ht.2.2.2]
    unfold vs; rw [ite_eq_left pos]
    exact gu.packedEnd g packed shift sh
  iintro %ret ⟨%he,%v,%vs,z,Hz,Hzc,%hv⟩; subst ret; wp_auto
  iapply HΦ; iframe; ipureintro
  exact ⟨hv.1,hv.2,ok⟩

end Perennial.math.big
