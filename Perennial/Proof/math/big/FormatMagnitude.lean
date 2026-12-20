/- Convert a normalized magnitude to a signed string of digits. -/
module

public import Perennial.Proof.math.big.RadixLength
public import Perennial.Proof.math.big.Karatsuba
public import Perennial.Proof.math.big.TextOutput
public import Perennial.Proof.math.big.PackedDigits
public import Perennial.Proof.math.big.BuildDivisors
public import Perennial.Proof.math.big.ConvertWords
public import Perennial.Spec.math.bits.TrailingZeros
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.big.getStack
public import Perennial.Spec.math.big.stack__free
public import Perennial.Spec.math.big.maxPow

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev outputLogAt (x : Nat) (base : w64) : Prop :=
  ∀ (n : w64), 2 ≤ sint.Z base → sint.Z base ≤ 62 →
    0 < x → sint.Z n = (x.log2 : Int) + 1 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math }}
      (App (Val (@! math.Log2)) (Val #(int64ToFloat64 base)))
    {{ (log : w64), RET #log; ⌜outputRoom x base n log⌝ }}

abbrev outputLog (x : Nat) : Prop :=
  ∀ base, outputLogAt (GF := GF) (hG := hG) x base

theorem wp_packedLog (log : math.Log2.spec (GF := GF) (hG := hG))
    {x : Nat} {base : w64} (size : x.log2+1 ≤ 2^53) (pow : base = base &&& -base) :
    outputLogAt (GF := GF) (hG := hG) x base := fun n lo hi _ bits => by
  iintro %Φ #Hpkg HΦ
  wp_apply log as %y %h
  iapply HΦ; ipureintro
  obtain ⟨d,dl,dh,db,_⟩ := packedBase base (by word) (by word) pow
  exact packed_room h ⟨d,dl,dh,db⟩ size bits

set_option maxHeartbeats 26000000 in
theorem wp_itoaAt {recursive : Bool} {magnitude : Nat} (base : w64)
    (small : recursive = false → (magnitude : Int) < radix 8)
    (estimate : outputLogAt (GF := GF) (hG := hG) magnitude base)
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (maxpow : maxPow.spec (GF := GF) (hG := hG))
    (fallback : base ≠ base &&& -base →
      divisorPowers (GF := GF) (hG := hG) recursive base ∧
      ∀ b n bb : w64, 2 ≤ b.toNat → b.toNat ≤ 62 →
      (0 < n.toNat ∧ n.toNat < 64) → bb.toNat = b.toNat^n.toNat →
      ∀ limit, convertAt (GF := GF) (hG := hG) recursive b n bb limit)
    (bitlen : nat.bitLen.spec (GF := GF) (hG := hG))
    (tz : math.bits.TrailingZeros.spec (GF := GF) (hG := hG)) :
    magnitudeTextAt (GF := GF) (hG := hG) magnitude base := fun x ws dq neg mag norm lo hi => by
  wp_start as Hx
  wp_auto
  wp_apply wp_with_defer as %defer Hdefer

  rw [decide_eq_false (show ¬sint.Z base < sint.Z (W64 2) by word)]
  wp_auto
  rw [decide_eq_false (by word)]
  wp_auto
  ihave %len := ownSlice_len $$ Hx
  by_cases empty : ws = []
  · subst ws
    simp only [List.length_nil] at len
    rw [decide_eq_true (by word)]
    wp_auto
    wp_apply wp_string_to_bytes as %r ⟨Hr,Hrc⟩
    iapply HΦ
    iframe
    simp only [natValue,Int.neg_zero,ite_self,radixText_zero]; iframe
  have pos := natValue_pos ws empty norm
  have lpos : 0 < ws.length := by cases ws with | nil => contradiction | cons => exact Nat.zero_lt_succ _
  rw [decide_eq_false (by word)]
  wp_auto
  wp_method_call
  wp_auto
  wp_apply bitlen x ws dq norm $$ [$Hx] as %n ⟨Hx,%hn⟩

  rw [ite_eq_right (by omega)] at hn
  rw [← mag,show (natValue ws).natAbs = (natValue ws).toNat by omega] at estimate
  wp_apply estimate n lo hi (by omega) hn as %log %bound
  wp_apply wp_float64_div as %q %hq
  obtain ⟨k,trunc,klo,khi,fit⟩ := bound q hq
  wp_apply wp_float64_to_int as %j %hj
  have je := hj k trunc (by omega) (by omega)
  subst j
  let size := if neg then W64 k + W64 1 + W64 1 else W64 k + W64 1
  have sizeFit : 0 ≤ sint.Z size ∧ k.toNat+1 ≤ size.toNat ∧
      (neg → k.toNat+2 ≤ size.toNat) := by cases neg <;> simp only [size,Bool.false_eq_true,↓reduceIte,false_implies,true_implies,and_true] <;> constructor <;> word
  have blo : 2 ≤ base.toNat := by word
  have bhi : base.toNat ≤ 62 := by word
  let v := (natValue ws).toNat
  let target := radixMagnitude base.toNat v
  have room : target.length ≤ k.toNat + 1 := (radixMagnitude_fit _ _ _ blo fit (by omega)).1
  let start := size.toNat - target.length
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ i_ptr ↦ size))) $$ [i]
  · unfold size; cases neg <;> wp_auto <;> iframe <;> ipureintro <;> rfl
  iintro %ret ⟨%eq,i⟩
  subst ret
  wp_auto
  wp_apply wp_slice_make2 (V := w8) size as %s ⟨Hs,Hsc⟩
  · ipureintro; exact sizeFit.1
  ihave %alloc := ownSlice_len $$ Hs
  rw [List.length_replicate] at alloc
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ x ↦*{dq} ws ∗
    s_ptr ↦ s ∗ i_ptr ↦ W64 start ∗ (∃ ds : GoString, s ↦* ds ∗ ⌜ds.drop start = target⌝) ∗
    ∃ f : Expr, defer ↦ func.mk BAnon BAnon f ∗ WP f {{ z, ⌜z = #()⌝ }})))
    $$ [x Hx i Hs s b Hdefer]
  by_cases pow : base = base &&& -base
  · rw [decide_eq_true pow]
    wp_auto
    obtain ⟨d,dl,dh,db,be⟩ := packedBase base blo bhi pow
    wp_apply tz base as %shift %hshift
    have he := hshift.2.1 d (by omega) be
    subst shift
    cases ws with
    | nil => contradiction
    | cons a tail =>

    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z x.len by word)]
    wp_apply wp_load_slice_index x (sint.Z (W64 0)) (a::tail) dq a (by decide) $$ [Hx] as Hx
    · iframe; ipureintro; rfl

    let words := a::tail
    have ini : pending a 64 (words.drop 1) = v := pending_word a tail
    have vp : 0 < v := by unfold v; omega
    have sl : sint.nat size = size.toNat := by word
    ihave HI : (∃ (j r u m : w64) (ds : GoString),
        "k" ∷ k_ptr ↦ j ∗ "i" ∷ i_ptr ↦ r ∗ "w" ∷ w_ptr ↦ u ∗ "nbits" ∷ nbits_ptr ↦ m ∗
        "Hs" ∷ s ↦* ds ∗ "%state" ∷ ⌜j.toNat ≤ words.length ∧ m.toNat ≤ 64 ∧
          u.toNat < 2^m.toNat ∧ ds.length = size.toNat ∧
          TextBuffer base.toNat start target r (pending u m.toNat (words.drop j.toNat)) ds⌝ :
          IProp GF) $$ [k i w nbits Hs]
    · iexists W64 1,size,a,W64 64,_
      iframe; ipureintro
      rw [List.length_replicate,sl,show (W64 1).toNat = 1 by decide,
        show (W64 64).toNat = 64 by decide,ini]
      refine ⟨lpos,by decide,a.isLt,rfl,?_,?_,?_⟩
      all_goals try rw [remainingText,ite_eq_right (show v ≠ 0 by omega)]
      · simp
      · change size.toNat = size.toNat - target.length + target.length; omega
      · rw [List.drop_of_length_le (by simp),List.append_nil]
    wp_for HI
    obtain ⟨jle,ml,us,dslen,buf⟩ := state
    change words.length = _ ∧ _ at len
    by_cases run : sint.Z j < sint.Z x.len
    · rw [decide_eq_true run]; first | rw [if_decide_eq] | rw [ite_eq_left rfl]
      wp_auto
      have lt : j.toNat < words.length := by word
      let rem := words.drop j.toNat
      let mask := (W64 1 <<< W64 d) - W64 1
      let step := fun (r u m : w64) (ds : GoString) =>
        m.toNat ≤ 64 ∧ u.toNat < 2^m.toNat ∧ ds.length = size.toNat ∧
        TextBuffer base.toNat start target r (pending u m.toNat rem) ds
      wp_bind (App (App (App (Val doFor) _) _) _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ s_ptr ↦ s ∗
        shift_ptr ↦ W64 d ∗ mask_ptr ↦ mask ∗ ∃ (i w n : w64) (bs : GoString),
          i_ptr ↦ i ∗ w_ptr ↦ w ∗ nbits_ptr ↦ n ∗ s ↦* bs ∗
          ⌜n.toNat < d ∧ step i w n bs⌝))) $$ [s shift mask i w nbits Hs]
      · ihave HJ : (∃ (i w n : w64) (bs : GoString),
          "s" ∷ s_ptr ↦ s ∗ "shift" ∷ shift_ptr ↦ W64 d ∗ "mask" ∷ mask_ptr ↦ mask ∗
          "i" ∷ i_ptr ↦ i ∗ "w" ∷ w_ptr ↦ w ∗ "nbits" ∷ nbits_ptr ↦ n ∗
          "Hs" ∷ s ↦* bs ∗ "%st" ∷ ⌜step i w n bs⌝ : IProp GF) $$ [s shift mask i w nbits Hs]
        · iexists r,u,m,ds; iframe; ipureintro; exact ⟨ml,us,dslen,buf⟩
        wp_for HJ
        by_cases full : uint.Z (W64 d) ≤ uint.Z n
        case neg =>
          rw [decide_eq_false full]; first | rw [if_decide_false_eq_true,if_decide_eq] | rw [ite_eq_right (by decide)]
          try rw [ite_eq_right (show ¬false = true by decide)]
          iframe; ipureintro; exact ⟨by word,st⟩
        rw [decide_eq_true full]; first | rw [if_decide_eq] | rw [ite_eq_left rfl]
        wp_auto
        obtain ⟨nl,small,bslen,text⟩ := st
        have dn : d ≤ n.toNat := by word
        have pend : 0 < pending w n.toNat rem := pending_pos w _ _ _ norm lt
        obtain ⟨ip,t⟩ := text.step blo pend
        have idx := text.index
        have remLt := Nat.lt_of_lt_of_le (Nat.mod_lt (pending w n.toNat rem) (show 0 < base.toNat by omega)) bhi
        obtain ⟨digit,rest⟩ := pending_full w n.toNat d rem dn
        rw [← db] at digit rest
        have dig : (w &&& mask).toNat = pending w n.toNat rem % base.toNat := by
          rw [digit,packedMask w d dh,db]
        rw [ite_eq_left (show 0 ≤ sint.Z (w &&& mask) by word),
          show sint.nat (w &&& mask) = pending w n.toNat rem % base.toNat by word,radixDigit_get _ remLt]
        wp_auto
        ihave %ls := ownSlice_len $$ Hs
        rw [ite_eq_left (by word)]
        wp_apply wp_store_slice_index s (sint.Z (i-W64 1)) bs
          (radixDigit (pending w n.toNat rem % base.toNat)) $$ [Hs] as Hs
        · iframe; ipureintro; word
        wp_for_post; iframe

        iexists i-W64 1,w >>> W64 d,n-W64 d,_
        iframe; ipureintro
        have sh : w >>> W64 d = w >>> d := by
          rw [BitVec.ushiftRight_eq',show (W64 d).toNat = d by word]
        unfold step
        rw [sh,show (n-W64 d).toNat = n.toNat-d by word,
          show (sint.Z (i-W64 1)).toNat = (i-W64 1).toNat by word,List.length_set,← rest]
        exact ⟨by omega,packedShift w _ _ dn small,bslen,t⟩
      iintro %ret ⟨%er,s,shift,mask,%p,%c,%l,%bs,i,w,nbits,Hs,%st⟩
      subst ret
      wp_auto
      obtain ⟨ld,ll,small,bslen,text⟩ := st
      let next := words[j.toNat]
      have hj : 0 ≤ sint.Z j := by word
      have get : (a::tail)[(sint.Z j).toNat]? = some next := by
        rw [show (sint.Z j).toNat = j.toNat by word]; exact List.getElem?_eq_getElem lt
      have remEq : rem = next :: words.drop (j+W64 1).toNat := by
        rw [show (j+W64 1).toNat = j.toNat+1 by word]; exact List.drop_eq_getElem_cons lt
      by_cases zero : l = W64 0
      · rw [decide_eq_true zero]
        wp_auto
        rw [ite_eq_left ⟨hj,run⟩]
        wp_apply wp_load_slice_index x (sint.Z j) (a::tail) dq next hj $$ [Hx] as Hx
        · iframe; ipureintro; exact get
        wp_for_post; iframe
        iexists j+W64 1,p,next,W64 64,bs
        iframe; ipureintro
        refine ⟨by word,by decide,next.isLt,bslen,?_⟩
        rw [zero,show (W64 0).toNat = 0 by decide,Nat.pow_zero] at small
        rw [zero,remEq,pending,show c.toNat = 0 by omega,show (W64 0).toNat = 0 by decide,
          Nat.pow_zero,Nat.one_mul,Nat.zero_add] at text
        rw [show (W64 64).toNat = 64 by decide,pending_word]; exact text
      rw [decide_eq_false zero]; wp_auto
      rw [ite_eq_left ⟨hj,run⟩]
      wp_apply wp_load_slice_index x (sint.Z j) (a::tail) dq next hj $$ [Hx] as Hx
      · iframe; ipureintro; exact get
      have pend : 0 < pending c l.toNat rem := pending_pos c _ _ _ norm lt
      obtain ⟨ip,t⟩ := text.step blo pend
      have idx := text.index
      have remLt := Nat.lt_of_lt_of_le (Nat.mod_lt (pending c l.toNat rem) (show 0 < base.toNat by omega)) bhi
      obtain ⟨digit,rest⟩ := pending_cross c next l.toNat d (words.drop (j+W64 1).toNat) small ld (by omega)
      rw [← remEq,← db] at digit rest
      have dig : ((c ||| (next <<< l)) &&& mask).toNat = pending c l.toNat rem % base.toNat := by
        rw [digit,packedMask _ d dh,db,BitVec.shiftLeft_eq']
      rw [ite_eq_left (show 0 ≤ sint.Z ((c ||| (next <<< l)) &&& mask) by word),
        show sint.nat ((c ||| (next <<< l)) &&& mask) = pending c l.toNat rem % base.toNat by word,
        radixDigit_get _ remLt]
      wp_auto
      ihave %ls := ownSlice_len $$ Hs
      rw [ite_eq_left (by word)]
      wp_apply wp_store_slice_index s (sint.Z (p-W64 1)) bs
        (radixDigit (pending c l.toNat rem % base.toNat)) $$ [Hs] as Hs
      · iframe; ipureintro; word
      rw [ite_eq_left ⟨hj,run⟩]
      wp_apply wp_load_slice_index x (sint.Z j) (a::tail) dq next hj $$ [Hx] as Hx
      · iframe; ipureintro; exact get
      wp_for_post; iframe
      iexists j+W64 1,p-W64 1,next >>> (W64 d-l),W64 64-(W64 d-l),_
      iframe; ipureintro
      rw [BitVec.ushiftRight_eq',show (W64 d-l).toNat = d-l.toNat by word,
        show (W64 64-(W64 d-l)).toNat = 64-(d-l.toNat) by word,
        show (sint.Z (p-W64 1)).toNat = (p-W64 1).toNat by word,List.length_set,← rest]
      exact ⟨by word,by omega,packedShift next 64 _ (by omega) next.isLt,bslen,t⟩
    rw [decide_eq_false run]
    rw [ite_eq_right (show ¬false = true by decide)]
    try rw [ite_eq_right (show ¬false = true by decide)]
    wp_auto
    rw [List.drop_of_length_le (show words.length ≤ j.toNat by word)] at buf
    simp only [pending,natValue,Int.toNat_zero,Nat.mul_zero,Nat.add_zero] at buf
    ihave HJ : (∃ (i w : w64) (bs : GoString),
        "i" ∷ i_ptr ↦ i ∗ "w" ∷ w_ptr ↦ w ∗ "Hs" ∷ s ↦* bs ∗
        "%st" ∷ ⌜bs.length = size.toNat ∧ TextBuffer base.toNat start target i w.toNat bs⌝ :
        IProp GF) $$ [i w Hs]
    · iexists r,u,ds; iframe; ipureintro; exact ⟨dslen,buf⟩
    wp_for HJ
    obtain ⟨bslen,text⟩ := st
    by_cases nz : w ≠ W64 0
    · rw [decide_eq_false nz]
      simp only [Bool.not_false,decide_true,↓reduceIte]
      wp_auto
      obtain ⟨ip,t⟩ := text.step blo (by word)
      have idx := text.index
      have remLt := Nat.lt_of_lt_of_le (Nat.mod_lt w.toNat (show 0 < base.toNat by omega)) bhi
      let mask := (W64 1 <<< W64 d) - W64 1
      have dig : (w &&& mask).toNat = w.toNat % base.toNat := by rw [packedMask w d dh,db]
      rw [ite_eq_left (show 0 ≤ sint.Z (w &&& mask) by word),
        show sint.nat (w &&& mask) = w.toNat % base.toNat by word,radixDigit_get _ remLt]
      wp_auto
      ihave %ls := ownSlice_len $$ Hs
      rw [ite_eq_left (by word)]
      wp_apply wp_store_slice_index s (sint.Z (i-W64 1)) bs (radixDigit (w.toNat % base.toNat))
        $$ [Hs] as Hs
      · iframe; ipureintro; word
      wp_for_post; iframe
      iexists i-W64 1,w >>> W64 d,_
      iframe; ipureintro
      rw [List.length_set,BitVec.ushiftRight_eq',show (W64 d).toNat = d by word,
        BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,← db,
        show (sint.Z (i-W64 1)).toNat = (i-W64 1).toNat by word]
      exact ⟨bslen,t⟩
    have zero : w = W64 0 := Classical.byContradiction nz
    subst w
    rw [decide_eq_true rfl]
    simp only [Bool.not_true,if_decide_false_eq_true,decide_true,↓reduceIte]

    obtain ⟨_,ri,txt⟩ := text
    simp only [show (W64 0).toNat = 0 by decide,remainingText,↓reduceIte,List.length_nil,
      Nat.add_zero,List.nil_append] at ri txt
    rw [show W64 start = i by word]
    iframe
    isplitr
    · ipureintro; rw [← ri]; exact txt.symm
    try wp_auto
    ipureintro; rfl
  · rw [decide_eq_false pow]
    wp_auto
    obtain ⟨powers,convert⟩ := fallback pow
    wp_apply get as %p Hp
    ihave %hp : ⌜p ≠ null⌝ $$ [Hp]
    · unfold ownStack
      icases Hp with ⟨%_,%_,Hp,-⟩
      iapply typedPointsto_not_null $$ Hp
    wp_apply maxpow base blo as %bb %digits ⟨%dl,%dh,%db,-⟩
    have table := powers p (W64 0) x.len digits bb blo bhi dl db (by
      intro h
      have le := normalized_fits ws 8 norm (by have := small h; omega)
      word)
    simp only [optionalStack,hp,↓reduceIte] at table
    wp_apply table $$ [$Hp] as %t ⟨Hp,%entries,Ht,%emptyTable⟩
    have copy := set slice.nil [] x ws (some dq) (by simp [sameInput]) slice.nil rfl rfl
    simp only [operand] at copy
    wp_apply copy $$ [$Hx] as %y ⟨Hy,Hyc,-,Hx⟩
    · isplitr
      · iapply ownSlice_nil
      iapply ownSliceCap_nil

    icases all_of_init $$ Hpkg with ⟨-,%two,%ed,%es,-,-,-,-,-,#Hleaf,%γ,#Hmutex⟩
    let zeros := List.replicate (sint.nat size) (zero_val w8)
    have sl : zeros.length = size.toNat := by unfold zeros; rw [List.length_replicate]; word
    have enough : v < base.toNat^zeros.length :=
      Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by omega) (by omega))
    have call := convert base digits bb blo bhi ⟨dl,dh⟩ db (entries.length+1)
      p (W64 0) y ws s zeros t entries (by omega) (fun e => .inl (emptyTable (.inl e))) norm enough (by
        intro ne; cases hr : recursive
        · exact absurd (emptyTable (.inr hr)) ne
        rfl)
    simp only [optionalStack,hp,↓reduceIte] at call
    ihave Hcleanup : (∃ f : Expr, defer ↦ func.mk BAnon BAnon f ∗ (ownStack p (W64 0) -∗ WP f {{ z, ⌜z = #()⌝ }}) : IProp GF) $$ [Hdefer]
    · iframe
      iintro Hp
      wp_apply free p (W64 0) $$ [$Hp]
      ipureintro; rfl
    wp_method_call; wp_auto
    wp_apply call $$ [$Hp $Hy $Hyc $Hs $Ht $Hleaf] as ⟨Hp,Hs,-⟩
    have layout := (radixMagnitude_fit _ _ _ blo enough (by omega)).2
    rw [sl] at layout
    rw [sl,layout]

    obtain ⟨head,tail,canon,ne⟩ := radixMagnitude_nonzero base.toNat v blo bhi (by unfold v; omega)
    have targetEq : target = head :: tail := canon
    have first : start < size.toNat := by unfold start; rw [targetEq,List.length_cons] at *; omega
    let bs := List.replicate start (W8 48) ++ target
    ihave %ls := ownSlice_len $$ Hs
    ihave HI : (∃ i : w64, "i" ∷ i_ptr ↦ i ∗ "%bound" ∷ ⌜i.toNat ≤ start⌝ : IProp GF) $$ [i]
    · iexists W64 0; iframe; ipureintro; exact Nat.zero_le _
    wp_for HI
    change bs.length = _ ∧ _ at ls
    have lenbs : bs.length = size.toNat := by
      unfold bs start; rw [List.length_append,List.length_replicate]; omega
    have ix : 0 ≤ sint.Z i ∧ sint.Z i < sint.Z s.len := by word
    rw [ite_eq_left ix]
    by_cases before : i.toNat < start
    · wp_apply wp_load_slice_index s (sint.Z i) bs _ (W8 48) ix.1 $$ [Hs] as Hs
      · iframe; ipureintro
        unfold bs
        rw [List.getElem?_append_left (by rw [List.length_replicate]; word),
          List.getElem?_replicate,ite_eq_left (by word)]
      rw [decide_eq_true rfl]; rw [ite_eq_left rfl]
      wp_auto
      wp_for_post; iframe; iexists i+W64 1; iframe; ipureintro; word
    have eq : i.toNat = start := by omega
    wp_apply wp_load_slice_index s (sint.Z i) bs _ head ix.1 $$ [Hs] as Hs
    · iframe; ipureintro
      unfold bs
      rw [List.getElem?_append_right (by rw [List.length_replicate]; word),List.length_replicate,
        show (sint.Z i).toNat = start by word,Nat.sub_self,targetEq]; rfl
    rw [decide_eq_false ne,if_decide_false_eq_true,if_decide_eq]
    rw [show W64 start = i by word]
    icases Hcleanup with ⟨%f,Hdefer,Hfree⟩
    iframe
    isplitr
    · ipureintro; simp [bs]
    iapply Hfree $$ Hp
  iintro %ret ⟨%eq,Hx,s,i,⟨%bs,Hs,%drop⟩,%f,Hdefer,Hfree⟩
  subst ret
  wp_auto

  ihave %ls := ownSlice_len $$ Hs
  have lenbs : bs.length = size.toNat := by word
  let offset := if neg then W64 start - W64 1 else W64 start
  let out := radixText (sint.nat base) (if neg then -natValue ws else natValue ws)
  have slen : size.toNat = sint.nat s.len := by word
  have startle : start ≤ size.toNat := Nat.sub_le _ _
  have sign : neg → 0 < start := by
    intro hn
    have extra := sizeFit.2.2 hn
    unfold start; omega
  have ok : 0 ≤ sint.Z offset ∧ sint.Z offset ≤ sint.Z s.len := by
    unfold offset; split
    · next h => have hpos := sign h; word
    · word
  have outEq : out = (if neg then [W8 45] else []) ++ target := by
    have be : sint.nat base = base.toNat := by word
    unfold out radixText target v
    rw [be]
    cases neg <;> simp only [Bool.false_eq_true,↓reduceIte,Int.natAbs_neg,
      show (natValue ws).natAbs = (natValue ws).toNat by omega]
    · rw [ite_eq_right (by omega)]
    · rw [ite_eq_left (by omega)]; rfl
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ i_ptr ↦ offset ∗ s_ptr ↦ s ∗
    ∃ ds : GoString, s ↦* ds ∗ ⌜ds.drop (sint.nat offset) = out⌝))) $$ [i s Hs]
  · cases neg
    · wp_auto; unfold offset; simp only [Bool.false_eq_true,↓reduceIte]
      iframe; ipureintro
      rw [outEq,show sint.nat (W64 start) = start by unfold start; word]
      exact drop
    wp_auto
    have roomSign := sign rfl
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index s (sint.Z (W64 start - W64 1)) bs (W8 45) $$ [Hs] as Hs
    · iframe; ipureintro; word
    unfold offset; simp only [↓reduceIte]
    iframe; ipureintro
    have next : sint.nat (W64 start - W64 1) + 1 = start := by word
    have access : (sint.Z (W64 start - W64 1)).toNat < bs.length := by word
    rw [outEq,List.set_eq_take_append_cons_drop,ite_eq_left access,
      List.drop_append_of_le_length (by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt access)]; exact Nat.le_refl _)]
    simp [sint.nat] at next ⊢
    rw [next,drop]
  iintro %ret ⟨%er,i,s,%ds,Hs,%suffix⟩
  subst ret
  wp_auto
  ihave %wf := ownSlice_wf $$ Hs
  ihave %ld := ownSlice_len $$ Hs
  rw [ite_eq_left (show 0 ≤ sint.Z offset ∧ sint.Z offset ≤ sint.Z s.len ∧ sint.Z s.len ≤ sint.Z s.cap from ⟨ok.1,ok.2,wf.2⟩)]
  wp_auto

  wp_bind f
  iapply (wp_wand (Φ := fun z => iprop(⌜z = #()⌝))) $$ [Hfree]
  · iexact Hfree
  iintro %z %ez; subst z
  wp_auto
  icases ownSlice_slice_with_cap offset s.len s ds ⟨ok.1,ok.2,Int.le_refl _⟩
    $$ [$Hs $Hsc] with ⟨-,Hr,Hrc⟩
  rw [subslice,← ld.1,List.take_length,suffix]
  iapply HΦ; iframe

theorem wp_itoa {magnitude : Nat}
    (estimate : outputLog (GF := GF) (hG := hG) magnitude)
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (maxpow : maxPow.spec (GF := GF) (hG := hG))
    (powers : ∀ b, divisorPowers (GF := GF) (hG := hG) true b)
    (convert : ∀ b n bb : w64, 2 ≤ b.toNat → b.toNat ≤ 62 →
      (0 < n.toNat ∧ n.toNat < 64) → bb.toNat = b.toNat^n.toNat →
      ∀ limit, convertAt (GF := GF) (hG := hG) true b n bb limit)
    (bitlen : nat.bitLen.spec (GF := GF) (hG := hG))
    (tz : math.bits.TrailingZeros.spec (GF := GF) (hG := hG)) :
    magnitudeText (GF := GF) (hG := hG) magnitude := fun b =>
  wp_itoaAt (recursive := true) b (by simp) (estimate b) get free set maxpow (fun _ => ⟨powers b,convert⟩) bitlen tz

/-- Up to eight words Go bypasses the shared table and the recursive division path. -/
theorem wp_smallRadix (base : w64) {m : Nat} (small : (m : Int) < radix 8)
    (log2 : math.Log2.spec (GF := GF) (hG := hG))
    (get : getStack.spec (GF := GF) (hG := hG))
    (free : stack.free.spec (GF := GF) (hG := hG))
    (set : nat.set.spec (GF := GF) (hG := hG))
    (maxpow : maxPow.spec (GF := GF) (hG := hG))
    (bitlen : nat.bitLen.spec (GF := GF) (hG := hG))
    (tz : math.bits.TrailingZeros.spec (GF := GF) (hG := hG))
    (div : nat.divW.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG)) :
    magnitudeTextAt (GF := GF) (hG := hG) m base := by
  refine wp_itoaAt (recursive := false) base (fun _ => small) ?_ get free set maxpow
    (fun _ => ⟨wp_leafDivisors base,wp_convertWords (recursive := false) div bitlen cmp
      (fun h => absurd h (by decide))⟩) bitlen tz
  intro n lo hi pos bits
  iintro %Φ #Hpkg HΦ
  wp_apply log2 as %log %h
  iapply HΦ; ipureintro
  have width := (Nat.log2_lt (by omega : m ≠ 0)).mpr (show m < 2^512 by
    rw [radix,← Int.pow_mul] at small; omega)
  exact radix_room (by word) (by word) h (by omega) bits

end Perennial.math.big
