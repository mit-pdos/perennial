/- Go's sign flags, base prefixes, digit case, precision and width. -/
module

public import Perennial.Proof.math.big.FormatState

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

def formatResult (opt : FormatOptions) (p : Loc) (x : Int) (ch : w32) (s : GoString) : Prop :=
  match outputBase ch with
  | some base => p ≠ null → s = formatted opt ch base x
  | none => fmt.SprintfOut go!"%%!%c(big.Int=%s)"
      [interface.mkOk go.rune #ch,interface.mkOk go.string #(receiverText p x 10)] s

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8192 in
theorem wp_format
    (write : writeMultiple.spec (GF := GF) (hG := hG))
    (fprintf : fmt.Fprintf.spec (GF := GF) (hG := hG))
    (fprint : fmt.Fprint.spec (GF := GF) (hG := hG))
    (p : Loc) (x : Int) (r : GoInterfaceOk) (ch : w32)
    (itoa : magnitudeTextAt (GF := GF) (hG := hG) x.natAbs ((outputBase ch).getD (W64 10)))
    (opt : FormatOptions) (S : GoString → IProp GF)
    (session : FormatSession (hG := hG) r S opt) (out : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ optionalInt p x ∗ S out }}
      (App (App (Val (p @!! go.GoType.PointerType Int'.ty @!! go!"Format"))
        (Val #(interface.ok r))) (Val #ch))
    {{ RET #(); optionalInt p x ∗ ∃ s : GoString, S (out ++ s) ∗ ⌜formatResult (hG := hG) opt p x ch s⌝ }} := by
  wp_start as ⟨Hp,HS⟩
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(optionalInt p x ∗
    ((⌜ret = executeVal⌝ ∗ s_ptr ↦ interface.ok r ∗ x_ptr ↦ p ∗ ch_ptr ↦ ch ∗ S out ∗
      ∃ b : w64, base_ptr ↦ b ∗ ⌜outputBase ch = some b ∧ 2 ≤ sint.Z b ∧ sint.Z b ≤ 62⌝) ∨
     (⌜ret = returnVal #()⌝ ∗ ∃ s : GoString, S (out ++ s) ∗ ⌜formatResult (hG := hG) opt p x ch s⌝)))))
    $$ [Hp HS s x ch base]
  · repeat' wp_if_destruct
    all_goals try (iframe Hp; ileft; iframe; ipureintro; decide)
    have invalid : outputBase ch = none := by unfold outputBase; grind
    rw [invalid] at itoa
    wp_apply wp_string p x itoa $$ [$Hp] as Hp
    wp_apply wp_slice_literal (V := GoInterface)
      [interface.mkOk go.rune #ch,interface.mkOk go.string #(receiverText p x 10)]
    isplitr; · ipureintro; rfl
    iintro %sl ⟨Hsl,-⟩
    wp_apply fprintf _ _ _ _ _ (S out) (fun s _ _ => S (out ++ s))
      $$ [Hsl HS] as %n %err ⟨-,%s',%result,HS⟩
    · iframe
      isplitr
      · iapply fmt.argsOk_of_argsWf
        exact fmt.ArgsWf.cons_int _ _ _ (.int32 _) (fmt.ArgsWf.cons_string _ _ fmt.ArgsWf.nil)
      iexists r; isplitr; · ipureintro; rfl
      iapply session.write.lend
    iframe Hp; iright; isplitr; · ipureintro; trivial
    iexists s'; iframe
    ipureintro
    rw [formatResult,invalid]; exact result

  iintro %ret ⟨Hp,(⟨%he,s,x,ch,HS,%b,base,%hb⟩ | ⟨%he,Hdone⟩)⟩
  rotate_left
  ·
    subst ret; wp_auto; iapply HΦ; iframe
  subst ret; wp_auto
  wp_if_destruct
  · wp_apply wp_slice_literal (V := GoInterface) [interface.mkOk go.string #(go!"<nil>")]
    isplitr; · ipureintro; rfl
    iintro %sl ⟨Hsl,-⟩
    wp_apply fprint _ _ _ _ (S out) iprop(True) (fun s _ _ => S (out ++ s))
      $$ [Hsl HS] as %n %err ⟨-,-,%s',HS⟩
    · iframe
      isplitr
      · iapply BigSepL.bigSepL_singleton.2
        rw [fmt.printArgOk]; ileft; ipureintro
        exact fmt.ArgsWf.cons_string go!"<nil>" [] fmt.ArgsWf.nil _ (List.Mem.head _)
      iexists r; isplitr; · ipureintro; rfl
      iapply session.write.lend
    iapply HΦ; iframe Hp; iexists s'; iframe
    ipureintro; rw [formatResult,hb.1]; simp
  iunfold optionalInt at Hp
  rw [ite_eq_right Hif]
  iunfold ownInt at Hp
  icases Hp with ⟨%v,%ws,Hp,Hw,Hc,%hx,%nw,%nz⟩
  wp_auto

  have signEq : v.neg' = decide (x < 0) := by
    have := natValue_nonneg ws
    cases neg : v.neg'
    · rw [neg,ite_eq_right (by decide)] at hx; simp [show ¬x < 0 by omega]
    have pos := natValue_pos ws (fun h => by rw [nz h] at neg; contradiction) nw
    rw [ite_eq_left neg] at hx; simp [show x < 0 by omega]
  have mag : (natValue ws).natAbs = x.natAbs := by rw [hx]; split <;> simp
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
    sign_ptr ↦ outputSign opt x ∗ s_ptr ↦ interface.ok r))) $$ [s sign]
  · rw [signEq]
    by_cases neg : x < 0
    · rw [decide_eq_true neg]; wp_auto
      rw [outputSign,ite_eq_left neg]; iframe; ipureintro; rfl
    rw [decide_eq_false neg]
    wp_auto
    wp_apply session.flag (W64 43)
    by_cases plus : opt.flag (W64 43) = true
    · rw [plus]; wp_auto
      rw [outputSign,ite_eq_right neg,ite_eq_left plus]; iframe; ipureintro; rfl
    rw [Bool.eq_false_iff.mpr plus]; wp_auto
    wp_apply session.flag (W64 32)
    cases sp : opt.flag (W64 32) <;> wp_auto <;>
      simp only [outputSign,neg,plus,sp,Bool.false_eq_true,↓reduceIte] <;> iframe
  iintro %ret ⟨%he,sign,s⟩; subst ret
  wp_auto
  wp_apply session.flag (W64 35)
  let pre := if opt.flag (W64 35) then
      if ch = W32 98 then go!"0b"
      else if ch = W32 111 then go!"0"
      else if ch = W32 120 then go!"0x"
      else if ch = W32 88 then go!"0X" else ([] : GoString)
    else []
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ prefix_ptr ↦ pre ∗ ch_ptr ↦ ch)))
    $$ [«prefix» ch]
  · unfold pre
    cases sharp : opt.flag (W64 35) <;> wp_auto
    · simp only [Bool.false_eq_true,↓reduceIte]; iframe
    repeat' wp_if_destruct
    all_goals first | (simp; iframe; done) | (rename_i h1 h2 h3; simp only [h1,h2,h3,Hif,↓reduceIte]; iframe)
  iintro %ret ⟨%he,Hpre,ch⟩; subst ret; wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ prefix_ptr ↦ outputPrefix opt ch)))
    $$ [Hpre]
  · wp_if_destruct
    · simp [outputPrefix]; iframe
    rw [outputPrefix,ite_eq_right Hif]; iframe
  iintro %ret ⟨%he,Hpre⟩; subst ret; wp_auto
  wp_method_call
  wp_auto
  rw [hb.1] at itoa
  wp_apply wp_unsignedText v.abs' ws (DFrac.own 1) b (mag.symm ▸ itoa) nw hb.2.1 hb.2.2
    $$ [$Hw] as %digits ⟨Hw,Hd,Hdc⟩
  rw [mag]
  let raw := radixMagnitude (sint.nat b) x.natAbs
  ihave %ld := ownSlice_len $$ Hd
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ digits_ptr ↦ digits ∗
    digits ↦* outputDigits ch raw))) $$ [digits Hd]
  · by_cases upper : ch = W32 88
    · rw [decide_eq_true upper,outputDigits,ite_eq_left upper]
      wp_auto
      rename_i key
      irename : (key ↦ zero_val w64 : IProp GF) => key
      ihave HI : (∃ (i j : w64) (v : w8),
        "i" ∷ i_ptr ↦ i ∗ "key" ∷ key ↦ j ∗ "d" ∷ d_ptr ↦ v ∗
        "Hd" ∷ digits ↦* upperPrefix raw i.toNat ∗
        "%hi" ∷ ⌜0 ≤ sint.Z i ∧ i.toNat ≤ raw.length⌝ : IProp GF) $$ [i key d Hd]
      · iexists W64 0,zero_val w64,zero_val w8
        simp only [upperPrefix,show (W64 0).toNat = 0 by decide,List.take_zero,List.drop_zero,
          List.map_nil,List.nil_append,raw]
        iframe; ipureintro; exact ⟨by decide,Nat.zero_le _⟩
      wp_for HI
      have len : raw.length = sint.nat digits.len := ld.1
      cleanup_bool_decide
      by_cases ilt : sint.Z i < sint.Z digits.len
      · rw [decide_eq_true ilt,ite_eq_left rfl]; wp_auto
        have lt : i.toNat < raw.length := by word
        obtain ⟨get,step⟩ := upperPrefix_step raw i.toNat lt
        rw [ite_eq_left (by word)]
        wp_apply wp_load_slice_index digits (sint.Z i) (upperPrefix raw i.toNat)
          (DFrac.own 1) raw[i.toNat] hi.1 $$ [Hd] as Hd
        · iframe; ipureintro; rw [show (sint.Z i).toNat = i.toNat by word]; exact get

        by_cases a : uint.Z (W8 97) ≤ uint.Z raw[i.toNat]
        · rw [decide_eq_true a]; wp_auto
          by_cases z : uint.Z raw[i.toNat] ≤ uint.Z (W8 122)
          · rw [decide_eq_true z]; wp_auto
            rw [ite_eq_left (by word)]
            wp_apply wp_store_slice_index digits (sint.Z i) (upperPrefix raw i.toNat)
              (W8 65 + (raw[i.toNat] - W8 97)) $$ [Hd] as Hd
            · iframe; ipureintro; simp [upperPrefix]; word
            rw [upperDigit,ite_eq_left ⟨a,z⟩] at step
            rw [show (sint.Z i).toNat = i.toNat by word,step]
            wp_for_post; iframe; iexists i+W64 1,i,raw[i.toNat]
            rw [show (i+W64 1).toNat = i.toNat+1 by word]; iframe; ipureintro; word
          rw [decide_eq_false z]; wp_auto
          rw [upperDigit,ite_eq_right (fun h => z h.2)] at step
          obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp get
          rw [← e,List.set_getElem_self] at step
          rw [step]
          wp_for_post; iframe; iexists i+W64 1,i,raw[i.toNat]
          rw [show (i+W64 1).toNat = i.toNat+1 by word]; iframe; ipureintro; word
        rw [decide_eq_false a]; wp_auto
        rw [upperDigit,ite_eq_right (fun h => a h.1)] at step
        obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp get
        rw [← e,List.set_getElem_self] at step
        rw [step]
        wp_for_post; iframe; iexists i+W64 1,i,raw[i.toNat]
        rw [show (i+W64 1).toNat = i.toNat+1 by word]; iframe; ipureintro; word
      rw [decide_eq_false ilt,ite_eq_right (by decide),ite_eq_right (by decide)]
      rw [show i.toNat = raw.length by word,upperPrefix,List.take_length,List.drop_length,List.append_nil]
      iframe
    rw [decide_eq_false upper,outputDigits,ite_eq_right upper]; wp_auto; iframe; ipureintro; rfl
  iintro %ret ⟨%he,digits,Hd⟩; subst ret; wp_auto
  wp_apply session.precision

  let ds := outputDigits ch raw
  ihave %ls := ownSlice_len $$ Hd
  have size : ds.length = sint.nat digits.len := ls.1
  have leq : W64 ds.length = digits.len := by word
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(digits_ptr ↦ digits ∗ digits ↦* ds ∗
    precisionSet_ptr ↦ opt.precisionSet ∗
    ((⌜ret = executeVal ∧ ¬omitDigits opt ds⌝ ∗ zeros_ptr ↦ precisionZeros opt ds) ∨
      ⌜ret = returnVal #() ∧ omitDigits opt ds⌝)))) $$ [digits Hd precisionSet precision zeros]
  · cases ps : opt.precisionSet <;> wp_auto
    · iframe; ileft; rw [precisionZeros,ite_eq_right (by simp [ps])]; iframe
      ipureintro; simp [omitDigits,ps]
    by_cases lt : sint.Z digits.len < sint.Z opt.precision
    · rw [decide_eq_true lt]; wp_auto
      iframe; ileft; rw [precisionZeros,leq,ite_eq_left ⟨ps,lt⟩]; iframe
      ipureintro; exact ⟨rfl,fun h => by unfold omitDigits at h; word⟩
    rw [decide_eq_false lt]; wp_auto
    rw [precisionZeros,leq,ite_eq_right (fun h => lt h.2)]
    by_cases one : digits.len = W64 1
    · rw [decide_eq_true one]; wp_auto
      have singleton : ∃ d : w8, ds = [d] := List.length_eq_one_iff.mp (by word)
      obtain ⟨d,eq⟩ := singleton
      rw [show outputDigits ch raw = [d] from eq]
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index digits (sint.Z (W64 0)) [d] (DFrac.own 1) d (by decide) $$ [Hd] as Hd
      · iframe; ipureintro; rfl
      rw [eq]; iframe
      by_cases zero : d = W8 48
      · rw [decide_eq_true zero]; wp_auto
        by_cases pz : opt.precision = W64 0
        · rw [decide_eq_true pz]; wp_auto; iright; ipureintro
          exact ⟨rfl,ps,pz,by rw [zero]; rfl⟩
        rw [decide_eq_false pz]; wp_auto; ileft; iframe; ipureintro
        exact ⟨rfl,fun h => pz h.2.1⟩
      rw [decide_eq_false zero]; wp_auto; ileft; iframe; ipureintro
      exact ⟨rfl,fun h => zero (List.cons.inj h.2.2).1⟩
    rw [decide_eq_false one]; wp_auto; iframe; ileft; iframe; ipureintro
    exact ⟨rfl,fun h => one (by rw [← leq,h.2.2]; rfl)⟩
  iintro %ret ⟨digits,Hd,precisionSet,H⟩
  icases H with (⟨%he,zeros⟩|%he)
  rotate_left
  · obtain ⟨rfl,skipZero⟩ := he
    wp_auto; iapply HΦ
    iunfold optionalInt; rw [ite_eq_right Hif]; iunfold ownInt
    isplitl [Hp Hw Hc]
    · iexists v,ws; iframe; ipureintro; exact ⟨hx,nw,nz⟩
    iexists ([] : GoString); rw [List.append_nil]; iframe; ipureintro
    rw [formatResult,hb.1]; intro; exact (ite_eq_left skipZero).symm
  obtain ⟨rfl,keep⟩ := he
  wp_auto
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %len
  wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %len'
  wp_apply session.width

  let sign := outputSign opt x
  let pre' := outputPrefix opt ch
  let pad := outputPadding opt sign pre' ds
  let n := W64 sign.length + W64 pre'.length + precisionZeros opt ds + W64 ds.length
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ s_ptr ↦ interface.ok r ∗
    left_ptr ↦ pad.left ∗ zeros_ptr ↦ pad.zeros ∗ right_ptr ↦ pad.right)))
    $$ [width length precisionSet s left zeros right]
  · rw [← leq]
    unfold pad outputPadding
    dsimp only
    cases ws' : opt.widthSet <;> wp_auto
    · rw [ite_eq_right (by simp)]; iframe; ipureintro; rfl
    by_cases more : sint.Z n < sint.Z opt.width
    · rw [decide_eq_true more,ite_eq_left ⟨rfl,more⟩]; wp_auto
      wp_apply session.flag (W64 45)
      cases minus : opt.flag (W64 45) <;> wp_auto
      · rw [ite_eq_right (by decide)]
        wp_apply session.flag (W64 48)
        cases zero : opt.flag (W64 48) <;> cases ps : opt.precisionSet <;> wp_auto <;>
          simp only [Bool.false_eq_true,Bool.true_eq_false,and_false,true_and,false_and,↓reduceIte] <;>
          iframe
      rw [ite_eq_left rfl]; iframe; ipureintro; rfl
    rw [decide_eq_false more,ite_eq_right (fun h => more h.2)]; wp_auto; iframe; ipureintro; rfl
  iintro %ret ⟨%he,s,left,zeros,right⟩; subst ret; wp_auto
  wp_apply write r S session.write out go!" " pad.left $$ [$HS] as HS
  wp_apply write r S session.write _ sign (W64 1) $$ [$HS] as HS
  wp_apply write r S session.write _ pre' (W64 1) $$ [$HS] as HS
  wp_apply write r S session.write _ go!"0" pad.zeros $$ [$HS] as HS
  wp_apply session.write _ digits ds $$ [$HS $Hd] as %count %err ⟨HS,Hd⟩
  wp_apply write r S session.write _ go!" " pad.right $$ [$HS] as HS
  iapply HΦ
  iunfold optionalInt; rw [ite_eq_right Hif]; iunfold ownInt
  isplitl [Hp Hw Hc]
  · iexists v,ws; iframe; ipureintro; exact ⟨hx,nw,nz⟩
  iexists fieldBytes opt sign pre' ds
  simp only [fieldBytes,List.replicate_one,
    List.flatten_singleton,List.append_assoc]
  iframe; ipureintro
  rw [formatResult,hb.1]; intro
  unfold formatted; dsimp only
  rw [ite_eq_right keep]
  simp only [fieldBytes,List.append_assoc]; rfl

end Perennial.math.big
