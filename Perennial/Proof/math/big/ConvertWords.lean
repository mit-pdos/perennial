/- Recursive digit conversion using a table of powers of the output base. -/
module

public import Perennial.Proof.math.big.DivisorTable
public import Perennial.Spec.math.big.nat__divW
@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem radixDigit_get (d : Nat) (lt : d < 62) :
    (go!"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")[d]? = some (radixDigit d) := by
  have h : ∀ i : Fin 62, (go!"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ")[i.val]? =
      some (radixDigit i.val) := by decide
  exact h ⟨d,lt⟩

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

abbrev convertAt (recursive : Bool) (b n bb : w64) (limit : Nat) : Prop :=
  ∀ (stk : Loc) (sn : w64) (q : GoSlice) (qs : List w64) (s : GoSlice) (bs : GoString)
    (t : GoSlice) (ds : List divisor), ds.length < limit → (ds = [] → t = slice.nil ∨ qs.length ≤ 8) →
    natNormalized qs → (natValue qs).toNat < b.toNat^bs.length → (t ≠ slice.nil → recursive = true) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ globalAddr leafSize ↦□ W64 8 ∗
       optionalStack stk sn ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗
       s ↦* bs ∗ conversionTable t b.toNat ds }}
      (App (App (App (App (App (App (Val (q @!! nat.ty @!! go!"convertWords"))
        (Val #stk)) (Val #s)) (Val #b)) (Val #n)) (Val #bb)) (Val #t))
    {{ RET #(); optionalStack stk sn ∗ s ↦* fixedDigits b.toNat bs.length (natValue qs).toNat ∗
      ∃ rs : List w64, q ↦* rs ∗ ownSliceCap w64 q (DFrac.own 1) }}

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
theorem wp_convertWords {recursive : Bool}
    (div : nat.divW.spec (GF := GF) (hG := hG))
    (bitlen : nat.bitLen.spec (GF := GF) (hG := hG))
    (cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (bigDiv : recursive = true → magnitudeDiv (GF := GF) (hG := hG))
    (b n bb : w64) (lo : 2 ≤ b.toNat) (hi : b.toNat ≤ 62)
    (hn : 0 < n.toNat ∧ n.toNat < 64) (pow : bb.toNat = b.toNat^n.toNat) :
    ∀ limit, convertAt (GF := GF) (hG := hG) recursive b n bb limit := by
  intro limit
  induction limit using Nat.strongRecOn with
  | ind limit ih =>
  intro stk sn src orig out bytes t ds depth empty norm0 fit0 enabled
  wp_start as ⟨#Hleaf,Hp,Hq,Hqc,Hs,#Ht⟩
  wp_auto
  ihave %wf0 := ownSlice_wf $$ Hq
  ihave Hb : (backing src src : IProp GF) $$ []
  · unfold backing; ileft; ipureintro; exact slice_slice_trivial (V := w64) _
  let result := fixedDigits b.toNat bytes.length (natValue orig).toNat
  let rest (q s : GoSlice) (qs : List w64) (bs : GoString) : IProp GF :=
    iprop(backing src q ∗ q ↦* qs ∗ ownSliceCap w64 q (DFrac.own 1) ∗ s ↦* bs ∗
      (s ↦* fixedDigits b.toNat bs.length (natValue qs).toNat -∗ out ↦* result) ∗
      ⌜natNormalized qs ∧ (natValue qs).toNat < b.toNat^bs.length⌝)
  ihave Hrest : rest src out orig bytes $$ [Hb Hq Hqc Hs]
  · unfold rest; iframe; isplit
    · iintro H; iexact H
    ipureintro; exact ⟨norm0,fit0⟩
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ optionalStack stk sn ∗
    b_ptr ↦ b ∗ bb_ptr ↦ bb ∗ ndigits_ptr ↦ n ∗ ∃ (q s : GoSlice) (qs : List w64) (bs : GoString),
    q_ptr ↦ q ∗ s_ptr ↦ s ∗ rest q s qs bs)))
    $$ [Hp Hrest q s b ndigits bb table stk]
  · by_cases nil : t = slice.nil
    · rw [decide_eq_true nil]; wp_auto; iframe; ipureintro; rfl
    rw [decide_eq_false nil]; wp_auto
    ihave #Hcopy := Ht
    iunfold conversionTable at Hcopy
    icases Hcopy with ⟨#Htable,#Hentries⟩
    ihave %lt := ownSlice_len $$ Htable
    ihave %wt := ownSlice_wf $$ Htable
    ihave HI : (∃ (v s r : GoSlice) (vs rs : List w64) (bs : GoString) (j : w64),
      "Hp" ∷ optionalStack stk sn ∗ "stk" ∷ stk_ptr ↦ stk ∗ "b" ∷ b_ptr ↦ b ∗
      "bb" ∷ bb_ptr ↦ bb ∗ "ndigits" ∷ ndigits_ptr ↦ n ∗ "table" ∷ table_ptr ↦ t ∗
      "q" ∷ q_ptr ↦ v ∗ "s" ∷ s_ptr ↦ s ∗ "r" ∷ r_ptr ↦ r ∗
      "Hrest" ∷ rest v s vs bs ∗ "Hr" ∷ r ↦* rs ∗ "Hrc" ∷ ownSliceCap w64 r (DFrac.own 1) ∗
      "index" ∷ index_ptr ↦ j ∗
      "%idx" ∷ ⌜sint.Z j < sint.Z t.len ∧ (0 ≤ sint.Z j ∨ vs.length ≤ 8)⌝ : IProp GF)
        $$ [Hp stk b bb ndigits table q s r Hrest index]
    · iexists src,out,slice.nil,orig,[],bytes,t.len-W64 1
      iframe; isplitr
      · iapply ownSlice_nil
      isplitr
      · iapply ownSliceCap_nil
      ipureintro
      have : ds.length = 0 → orig.length ≤ 8 := fun e =>
        (empty (List.eq_nil_of_length_eq_zero e)).resolve_left nil
      word
    wp_for HI
    cleanup_bool_decide
    by_cases large : sint.Z (W64 8) < sint.Z v.len
    case neg =>
      rw [decide_eq_false large,ite_eq_right (by decide),ite_eq_right (by decide)]
      iframe
    rw [decide_eq_true large,ite_eq_left rfl]; wp_auto
    iunfold rest at Hrest
    icases Hrest with ⟨Hb,Hq,Hqc,Hs,Hclose,%hv⟩
    ihave %lv := ownSlice_len $$ Hq
    have more : 8 < vs.length := by word
    have pos := natValue_pos vs (by intro h; simp [h] at more) hv.1
    wp_method_call; wp_auto
    wp_apply bitlen v vs _ hv.1 $$ [$Hq] as %max ⟨Hq,%hm⟩
    rw [ite_eq_right (by omega)] at hm

    have mid : sint.Z (BitVec.sshiftRight' max (W64 1)) < sint.Z max := by
      rw [show sint.Z (BitVec.sshiftRight' max (W64 1)) = sint.Z max / 2 by
        simp only [sint.Z,BitVec.toInt_sshiftRight',Int.shiftRight_eq_div_pow]; rfl]; omega
    let candidate (k : w64) (d : divisor) (ws : List w64) : IProp GF :=
      iprop(sliceIndexRef divisor (sint.Z k) t ↦□ d ∗ d.bbb' ↦*□ ws ∗
        ⌜0 ≤ sint.Z k ∧ sint.Z k < sint.Z t.len ∧ DivisorEntry b.toNat k.toNat d ws ∧
          natValue ws < natValue vs⌝)
    wp_bind (App (App (App (Val doFor) _) _) _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ table_ptr ↦ t ∗
      ∃ k : w64, index_ptr ↦ k ∗ ⌜0 ≤ sint.Z k ∧ sint.Z k < sint.Z t.len⌝ ∗
      (⌜k = W64 0⌝ ∨ ∃ (d : divisor) (ws : List w64), candidate (k-W64 1) d ws))))
      $$ [index table minLength]
    · ihave HJ : (∃ k : w64, "index" ∷ index_ptr ↦ k ∗ "table" ∷ table_ptr ↦ t ∗
          "minLength" ∷ minLength_ptr ↦ BitVec.sshiftRight' max (W64 1) ∗
          "%hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k < sint.Z t.len⌝ : IProp GF) $$ [index table minLength]
      · iexists j; iframe; ipureintro; exact ⟨idx.2.resolve_right (by omega),idx.1⟩
      wp_for HJ
      by_cases kp : sint.Z (W64 0) < sint.Z k
      case neg =>
        rw [decide_eq_false kp]; wp_auto; rw [if_decide_false_eq_true,if_decide_eq]
        iframe; isplit; · ipureintro; exact hk
        ileft; ipureintro; word
      rw [decide_eq_true kp]; wp_auto
      have prev : 0 ≤ sint.Z (k-W64 1) ∧ sint.Z (k-W64 1) < sint.Z t.len := by word
      icases conversionTable.entry t b.toNat ds _ prev $$ Ht with ⟨%d,%ws,Hd,#Hw,%hd⟩
      ihave Hfld := Hd
      iStructNamed Hfld
      rw [ite_eq_left prev]; wp_auto
      by_cases high : sint.Z (BitVec.sshiftRight' max (W64 1)) < sint.Z d.nbits'
      · rw [decide_eq_true high,if_decide_eq]; wp_auto
        wp_for_post; iframe; iexists k-W64 1; iframe; ipureintro; exact prev
      rw [decide_eq_false high,if_decide_false_eq_true,if_decide_eq]
      iframe; isplit; · ipureintro; exact hk
      iright; iexists d,ws; unfold candidate; iframe Hw Hd; ipureintro
      exact ⟨prev.1,prev.2,hd,hd.less pos (by omega)⟩
    iintro %ret ⟨%he,table,%k,index,%hk,Hprev⟩; subst ret; wp_auto

    icases conversionTable.entry t b.toNat ds k hk $$ Ht with ⟨%d,%ws,#Hd,#Hw,%hd⟩
    ihave Hfld := Hd
    iStructNamed Hfld
    rw [ite_eq_left hk]; wp_auto
    wp_bind (If (Val _) _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = #(decide (natValue vs ≤ natValue ws))⌝ ∗
      table_ptr ↦ t ∗ index_ptr ↦ k ∗ q_ptr ↦ v ∗ v ↦* vs))) $$ [table index q Hq]
    · by_cases ge : sint.Z max ≤ sint.Z d.nbits'
      · rw [decide_eq_true ge]; wp_auto
        rw [ite_eq_left hk]; wp_auto
        wp_method_call; wp_auto
        wp_apply cmp d.bbb' v ws vs DFrac.discard _ (fun _ => hd.normal) (fun _ => hv.1)
          $$ [$Hw $Hq] as ⟨-,Hq⟩
        iframe; ipureintro
        have same : sint.Z (W64 0) ≤ sint.Z (W64 (natValue ws - natValue vs).sign) ↔
            natValue vs ≤ natValue ws := by
          by_cases lt : natValue ws < natValue vs
          · rw [Int.sign_eq_neg_one_of_neg (by omega)]; word
          by_cases eq : natValue ws = natValue vs
          · rw [eq,Int.sub_self,show Int.sign 0 = 0 by rfl]; word
          rw [Int.sign_eq_one_of_pos (by omega)]; word
        simp only [same]
      rw [decide_eq_false ge]; wp_auto
      rw [decide_eq_false (show ¬natValue vs ≤ natValue ws by have := hd.less pos (by omega); omega)]
      iframe; ipureintro; rfl
    iintro %ret ⟨%he,table,index,q,Hq⟩; subst ret; wp_auto
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      ∃ (i : w64) (e : divisor) (es : List w64), index_ptr ↦ i ∗ candidate i e es)))
      $$ [index Hprev]
    · by_cases ge : natValue vs ≤ natValue ws
      · rw [decide_eq_true ge]; wp_auto
        icases Hprev with (%zero | ⟨%e,%es,He⟩)
        · have le := hd.first (by rw [zero]; rfl)
          have := natValue_lt_of_length_lt ws vs hv.1 (by omega)
          omega
        iunfold candidate at He
        icases He with ⟨Hptr,Hes,%valid⟩
        rw [decide_eq_false (show ¬sint.Z (k-W64 1) < sint.Z (W64 0) by word)]; wp_auto
        unfold candidate; iframe Hptr Hes; iframe; ipureintro; exact ⟨rfl,valid⟩
      rw [decide_eq_false ge]; wp_auto
      unfold candidate; iframe Hd Hw; iframe; ipureintro; exact ⟨rfl,hk.1,hk.2,hd,by omega⟩
    iintro %ret ⟨%he,%i,%e,%es,index,He⟩; subst ret; wp_auto
    iunfold candidate at He
    icases He with ⟨Hptr,#Hes,%valid⟩
    obtain ⟨nn,ub,entry,small⟩ := valid
    iStructNamed Hptr
    rw [ite_eq_left ⟨nn,ub⟩]; wp_auto
    wp_method_call; wp_auto
    have frame := division_frame (GF := GF) v r v e.bbb' vs rs vs es none (some DFrac.discard)
      (fun _ => .inl ⟨rfl,rfl⟩) (by simp [divisionAlias])
    have call := bigDiv (enabled nil) stk sn _ _ v r v e.bbb' vs es hv.1 entry.normal entry.positive frame
    simp only [operand] at call
    wp_apply call $$ [$Hp $Hq $Hqc $Hr $Hrc $Hes]
      as %q' %r' ⟨%qs',%rs',Hp,-,Hq,Hqc,Hback,Hr,Hrc,%split⟩
    rw [ite_eq_left ⟨nn,ub⟩]; wp_auto
    ihave %ls := ownSlice_len $$ Hs
    ihave %sw := ownSlice_wf $$ Hs
    let h := s.len - e.ndigits'
    have dn := entry.digits
    have room := entry.room lo (by omega) hv.2
    have hl : 0 ≤ sint.Z h ∧ sint.Z h ≤ sint.Z s.len := by unfold h; word
    have total : bs.length = h.toNat + e.ndigits'.toNat := by unfold h; word
    have rem : (natValue rs').toNat < b.toNat ^ e.ndigits'.toNat := by
      rw [← entry.power]; have := natValue_nonneg rs'; omega
    have eq : (natValue vs).toNat =
        (natValue qs').toNat * b.toNat ^ e.ndigits'.toNat + (natValue rs').toNat := by
      have qp := natValue_nonneg qs'
      have dp := natValue_nonneg es
      rw [split.2.2.1,← entry.power,Int.toNat_add (Int.mul_nonneg qp dp) (natValue_nonneg _),
        Int.toNat_mul qp dp]
    have fit : (natValue qs').toNat < b.toNat ^ h.toNat := by
      have bound := hv.2
      rw [total,Nat.pow_add,eq] at bound
      exact Nat.lt_of_mul_lt_mul_right (by omega : (natValue qs').toNat * b.toNat ^ e.ndigits'.toNat <
        b.toNat^h.toNat * b.toNat^e.ndigits'.toNat)
    have shorter : (ds.take (sint.nat i)).length < ds.length := by simp; word
    have baseCase : ds.take (sint.nat i) = [] →
        slice.slice t divisor (W64 0) i = slice.nil ∨ rs'.length ≤ 8 := by
      intro empty'
      have le := congrArg List.length empty'
      simp only [List.length_take,List.length_nil] at le
      have first := entry.first (by word)
      right
      by_cases ok : rs'.length ≤ 8
      · exact ok
      have := natValue_lt_of_length_lt es rs' split.2.1 (by omega)
      omega
    rw [ite_eq_left (by unfold h at hl; word)]; wp_auto
    rw [ite_eq_left (by word)]; wp_auto
    wp_method_call; wp_auto
    icases (ownSlice_split_all h s (DFrac.own 1) bs hl).1 $$ Hs with ⟨Hlo,Hhi⟩
    ihave #Hsub := conversionTable.take t b.toNat ds i ⟨nn,by omega⟩ $$ Ht
    have lenHi : (bs.drop (sint.nat h)).length = e.ndigits'.toNat := by rw [List.length_drop]; word
    wp_apply ih ds.length depth stk sn r' rs' (slice.slice s w8 h s.len) (bs.drop (sint.nat h))
      (slice.slice t divisor (W64 0) i) (ds.take (sint.nat i)) shorter baseCase split.2.1
      (by rw [lenHi]; exact rem) (fun _ => enabled nil) $$ [$Hleaf $Hp $Hr $Hrc $Hhi $Hsub] as ⟨Hp,Hhi,%us,Hr,Hrc⟩
    rw [ite_eq_left (by unfold h at hl; word)]; wp_auto
    wp_for_post; iframe
    iexists q',slice.slice s w8 (W64 0) h,r',qs',us,bs.take (sint.nat h),i
    ihave Hb := backing.trans src v q' wf0 $$ [$Hb $Hback]
    have lenLo : (bs.take (sint.nat h)).length = h.toNat := by rw [List.length_take]; word
    ihave Hnew : rest q' (slice.slice s w8 (W64 0) h) qs' (bs.take (sint.nat h)) $$ [Hclose Hhi Hb Hq Hqc Hlo]
    · unfold rest; rw [lenHi,lenLo]
      iframe; isplitl [Hclose Hhi]
      · iintro Hlo
        iapply Hclose
        rw [total]
        iapply conversion_join s h b.toNat e.ndigits'.toNat _ _ _ hl eq rem $$ Hhi Hlo
      ipureintro; exact ⟨split.1,fit⟩
    iframe; ipureintro; exact ⟨ub,.inl nn⟩
  iintro %ret ⟨%he,Hp,b,bb,ndigits,%q,%s,%qs,%bs,q,s,Hrest⟩; subst ret; wp_auto
  iunfold rest at Hrest
  icases Hrest with ⟨Hsrc,Hq,Hqc,Hs,Hclose,%hv⟩
  have norm := hv.1

  ihave %wf := ownSlice_wf $$ Hq
  ihave Hb : (backing q q : IProp GF) $$ []
  · unfold backing; ileft; ipureintro; exact slice_slice_trivial (V := w64) _
  let target := fixedDigits b.toNat bs.length (natValue qs).toNat
  ihave %ls := ownSlice_len $$ Hs
  have bbpos : 0 < uint.Z bb := by
    have := Nat.pow_pos (n := n.toNat) (show 0 < b.toNat by omega); word
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ s_ptr ↦ s ∗
    (∃ rs : List w64, q ↦* rs ∗ ownSliceCap w64 q (DFrac.own 1)) ∗
    ∃ (i : w64) (xs : List w8), i_ptr ↦ i ∗ s ↦* xs ∗
    ⌜0 ≤ sint.Z i ∧ DigitBuffer b.toNat target i.toNat 0 xs⌝)))
    $$ [q Hq Hqc Hb s Hs i r b bb ndigits]
  · by_cases ten : b = W64 10
    all_goals first | (rw [decide_eq_true ten]) | (rw [decide_eq_false ten])
    all_goals
      ihave HI : (∃ (v : GoSlice) (vs : List w64) (xs : List w8) (i r : w64),
        "q" ∷ q_ptr ↦ v ∗ "Hq" ∷ v ↦* vs ∗ "Hqc" ∷ ownSliceCap w64 v (DFrac.own 1) ∗
        "s" ∷ s_ptr ↦ s ∗ "Hs" ∷ s ↦* xs ∗ "i" ∷ i_ptr ↦ i ∗ "r" ∷ r_ptr ↦ r ∗
        "Hb" ∷ backing q v ∗
        "b" ∷ b_ptr ↦ b ∗ "bb" ∷ bb_ptr ↦ bb ∗ "ndigits" ∷ ndigits_ptr ↦ n ∗
        "%state" ∷ ⌜natNormalized vs ∧ 0 ≤ sint.Z i ∧
          DigitBuffer b.toNat target i.toNat (natValue vs).toNat xs⌝ : IProp GF)
          $$ [q Hq Hqc Hb s Hs i r b bb ndigits]
      · iexists q,qs,bs,s.len,zero_val w64
        iframe; ipureintro
        exact ⟨norm,ls.2,by rw [show BitVec.toNat s.len = bs.length by word]; exact DigitBuffer.start _ _ _⟩
      wp_auto
      wp_for HI
      by_cases more : sint.Z (W64 0) < sint.Z v.len
      case neg =>
        rw [decide_eq_false more]; first | rw [if_decide_false_eq_true,if_decide_eq] | rw [ite_eq_right (by decide),ite_eq_right (by decide)]
        ihave %lv := ownSlice_len $$ Hq
        have empty : vs = [] := List.eq_nil_of_length_eq_zero (by word)
        rw [empty] at state
        icases backing.recover q v vs wf $$ [$Hb $Hq $Hqc] with ⟨%rs,Hq,Hqc⟩
        iframe; ipureintro; exact state.2
      rw [decide_eq_true more]; first | rw [if_decide_eq] | rw [ite_eq_left rfl]
      wp_auto
      wp_method_call; wp_auto
      have call := div v v vs vs none bb (fun _ => ⟨rfl,rfl⟩) state.1 bbpos
      simp only [operand] at call
      wp_apply call $$ [$Hq $Hqc] as %t %rem ⟨%ts,Hq,Hqc,Hback,-,%ht⟩
      ihave Hb := backing.trans q v t wf $$ [$Hb $Hback]
      let y := (natValue ts).toNat
      have eq : (natValue vs).toNat = y * b.toNat^n.toNat + rem.toNat := by
        have := natValue_nonneg ts
        rw [ht.2.1,← pow]
        unfold y uint.Z
        rw [Int.toNat_add (by exact Int.mul_nonneg this (by omega)) (by omega),
          Int.toNat_mul this (by omega)]
        simp
      have lt : rem.toNat < b.toNat^n.toNat := by rw [← pow]; word
      wp_bind (App (App (App (Val doFor) _) _) _)
      iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ s_ptr ↦ s ∗
        b_ptr ↦ b ∗ ndigits_ptr ↦ n ∗ ∃ (j r : w64) (ds : List w8),
        i_ptr ↦ j ∗ r_ptr ↦ r ∗ s ↦* ds ∗
        ⌜0 ≤ sint.Z j ∧ DigitBuffer b.toNat target j.toNat y ds⌝))) $$ [s b ndigits i r j Hs]

      · ihave HJ : (∃ (k l w : w64) (ds : List w8),
          "s" ∷ s_ptr ↦ s ∗ "Hs" ∷ s ↦* ds ∗ "b" ∷ b_ptr ↦ b ∗
          "ndigits" ∷ ndigits_ptr ↦ n ∗ "i" ∷ i_ptr ↦ k ∗ "j" ∷ j_ptr ↦ l ∗ "r" ∷ r_ptr ↦ w ∗
          "%inner" ∷ ⌜0 ≤ sint.Z k ∧ l.toNat ≤ n.toNat ∧
            w.toNat < b.toNat^(n.toNat-l.toNat) ∧
            DigitBuffer b.toNat target k.toNat (y*b.toNat^(n.toNat-l.toNat)+w.toNat) ds⌝ : IProp GF)
            $$ [s b ndigits i r j Hs]
        · iexists i,W64 0,rem,xs; iframe; ipureintro
          rw [show (W64 0).toNat = 0 by decide,Nat.sub_zero,← eq]
          exact ⟨state.2.1,Nat.zero_le _,lt,state.2.2⟩
        wp_for HJ
        obtain ⟨kn,ln,wn,buf⟩ := inner
        by_cases run : sint.Z l < sint.Z n
        case neg =>
          rw [decide_eq_false run]; wp_auto
          try rw [if_decide_false_eq_true,if_decide_eq]
          iframe; ipureintro
          exact ⟨kn,buf.doneChunk wn (.inl (by word))⟩
        rw [decide_eq_true run]; wp_auto
        by_cases left : sint.Z (W64 0) < sint.Z k
        case neg =>
          rw [decide_eq_false left]; rw [if_decide_false_eq_true,if_decide_eq]
          iframe; ipureintro; exact ⟨kn,buf.doneChunk wn (.inr (by word))⟩
        rw [decide_eq_true left]; rw [if_decide_eq]
        wp_auto
        ihave %ld := ownSlice_len $$ Hs
        have bound := buf.index

        try rw [ite_eq_right (show ¬uint.Z b = 0 by word)]; wp_auto
        have remSmall : w.toNat % b.toNat < 62 :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hi
        first
        | have he : b = W64 10 := ten
          have eq : W8 48 + W8 (uint.Z (w - w / W64 10 * W64 10)) = radixDigit (w.toNat%b.toNat) := by
            have ascii : ∀ i : Fin 10, (radixDigit i.val).toNat = i.val+48 := by decide
            rw [he,show (W64 10).toNat = 10 by decide]
            have h := ascii ⟨w.toNat%10,by omega⟩
            simp only at h
            word
          rw [eq]
        | have val : (w%b).toNat = w.toNat%b.toNat := by simp
          rw [ite_eq_left (show 0 ≤ sint.Z (w%b) by word),
            show sint.nat (w%b) = w.toNat%b.toNat by word,radixDigit_get _ remSmall]
          wp_auto
        rw [ite_eq_left (by word)]
        wp_apply wp_store_slice_index s (sint.Z (k-W64 1)) ds (radixDigit (w.toNat%b.toNat))
          $$ [Hs] as Hs
        · iframe; ipureintro; word
        first
        | rw [← show b = W64 10 from ten]
        | rw [ite_eq_right (by word)]; wp_auto
        wp_for_post; iframe
        iexists k-W64 1,l+W64 1,w/b,ds.set (sint.Z (k-W64 1)).toNat (radixDigit (w.toNat%b.toNat))
        iframe; ipureintro
        have dec : k.toNat = (k-W64 1).toNat+1 := by word
        have rest : n.toNat-l.toNat = n.toNat-(l+W64 1).toNat+1 := by word
        rw [dec,rest] at buf
        rw [rest,Nat.pow_succ] at wn
        rw [BitVec.toNat_udiv,show (sint.Z (k-W64 1)).toNat = (k-W64 1).toNat by word]
        exact ⟨by word,by word,(Nat.div_lt_iff_lt_mul (by omega : 0 < b.toNat)).mpr wn,buf.chunk lo⟩
      iintro %ret ⟨%he,s,b,ndigits,%j,%r,%ds,i,r,Hs,%hj⟩; subst ret
      wp_for_post; iframe
      iexists t,ts,ds,j,r
      iframe; ipureintro; exact ⟨ht.1,hj⟩
  iintro %ret ⟨%he,s,Horig,%i,%xs,i,Hs,%start⟩; subst ret; wp_auto
  ihave HI : (∃ (k : w64) (ds : List w8), "i" ∷ i_ptr ↦ k ∗ "s" ∷ s_ptr ↦ s ∗
    "Hs" ∷ s ↦* ds ∗ "%buf" ∷ ⌜0 ≤ sint.Z k ∧ DigitBuffer b.toNat target k.toNat 0 ds⌝ : IProp GF)
    $$ [i s Hs]
  · iexists i,xs; iframe; ipureintro; exact start
  wp_for HI
  by_cases pos : sint.Z (W64 0) < sint.Z k
  · rw [decide_eq_true pos]; first | rw [if_decide_eq] | rw [ite_eq_left rfl]
    wp_auto
    ihave %ld := ownSlice_len $$ Hs
    have bound := buf.2.index
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index s (sint.Z (k-W64 1)) ds (W8 48) $$ [Hs] as Hs
    · iframe; ipureintro; word
    wp_for_post; iframe
    iexists k-W64 1,ds.set (sint.Z (k-W64 1)).toNat (W8 48)
    iframe; ipureintro
    have tail := buf.2
    rw [show k.toNat = (k-W64 1).toNat+1 by word] at tail
    rw [show (sint.Z (k-W64 1)).toNat = (k-W64 1).toNat by word]
    exact ⟨by word,tail.pad⟩
  rw [decide_eq_false pos]; first | rw [if_decide_false_eq_true,if_decide_eq] | rw [ite_eq_right (by decide),ite_eq_right (by decide)]
  wp_auto
  have tail := buf.2
  rw [show k.toNat = 0 by word] at tail
  rw [tail.finish]
  icases Horig with ⟨%old,Hbuf,Hcap⟩
  icases backing.recover src q old wf0 $$ [$Hsrc $Hbuf $Hcap] with ⟨%scratch,Hbuf,Hcap⟩
  iapply HΦ; iframe Hp; isplitl [Hs Hclose]
  · iapply Hclose; iexact Hs
  iexists scratch; iframe

end Perennial.math.big
