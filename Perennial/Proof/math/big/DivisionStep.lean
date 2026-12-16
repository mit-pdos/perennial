/-
Induction on divisor length in nat.divRecursiveStep.
-/
module

public import Perennial.Proof.math.big.DivisionProduct
public import Perennial.Proof.math.big.CorrectionLoop

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem wp_divRecursiveStep_succ {N M : Nat}
    (step : divisionStep (GF := GF) (hG := hG) N)
    (mul : paddedMul (GF := GF) (hG := hG) M)
    (hmax : N+1 ≤ 2*M+3)
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_subVW : math.big.subVW.spec (GF := GF) (hG := hG))
    (wp_subVV : math.big.subVV.spec (GF := GF) (hG := hG))
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG))
    (wp_divBasic : nat.divBasic.spec (GF := GF) (hG := hG)) :
    divisionStep (GF := GF) (hG := hG) (N+1) :=
    fun p s F q u v qs us vs dq depth hn hv hcap hz room hc => by
  by_cases small : vs.length ≤ 39
  · exact wp_divRecursiveStep_small wp_norm wp_divBasic p s F q u v qs us vs dq depth
      small hv hcap hz room hc
  have h40 : 40 ≤ vs.length := by omega
  wp_start as ⟨Hp, HF, Hq, Hu, Hv⟩
  ihave %lu := ownSlice_len $$ Hu
  ihave %lv := ownSlice_len $$ Hv
  wp_apply wp_with_defer as %defer Hdefer
  wp_method_call
  wp_auto
  wp_apply wp_norm u us _ $$ Hu as %a ⟨Hu, %ha⟩
  wp_method_call
  wp_auto
  wp_apply wp_norm v vs _ $$ Hv as %b ⟨Hv, %hb⟩
  obtain ⟨be, b0, bl, _, bv⟩ := hb
  have l := norm_length vs (sint.nat b.len) hv.normal (by word) bv
  have eb : b = v := by
    rw [be, show b.len = v.len by word, ← slice_slice_trivial (V := w64)]
  subst b
  obtain ⟨ae, a0, al, an, av⟩ := ha
  wp_if_destruct
  · wp_apply wp_slice_clear $$ Hq as Hq
    iapply HΦ
    iexists _, us
    iframe
    isplitl [Hp]
    · unfold stackAfter; ileft; iexact Hp
    ipureintro
    have he : natValue us = 0 := by
      rw [← av, Hif, show sint.nat (W64 0) = 0 from rfl, List.take_zero]; rfl
    have hq : natValue (List.replicate qs.length (zero_val w64)) = 0 := natValue_pad [] _
    have hvp := natValue_pos vs (by have := hv.1; intro h; simp [h] at this) hv.normal
    rw [hq, he, Int.zero_mul, Int.zero_add]
    exact ⟨rfl, hvp⟩
  icases big_of_init $$ Hpkg with ⟨-, -, -, -, -, #Hthreshold⟩
  wp_auto
  rw [decide_eq_false (show ¬ sint.Z v.len < sint.Z (W64 40) by word)]
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iexists qs, us
    iframe
    isplitl [Hp]
    · unfold stackAfter; ileft; iexact Hp
    ipureintro
    rw [hz, Int.zero_mul, Int.zero_add, ← av]
    exact ⟨rfl, natValue_lt_of_length_lt _ _ hv.normal (by rw [List.length_take]; word)⟩
  ihave %bu := words_bound $$ Hu
  ihave %bv := words_bound $$ Hv
  unfold maxAddr at bu bv
  ihave %lq := ownSlice_len $$ Hq
  let m := a.len - v.len
  let B := v.len.sdiv (W64 2)
  let k := B - W64 1
  have hm : 0 ≤ sint.Z m := by unfold m; word
  iunfold stackTop at Hp
  icases Hp with ⟨Hp, Hcap⟩
  wp_apply wp_save p s $$ Hp as Hp
  have hB : sint.nat B = vs.length / 2 := by unfold B; word
  have hB0 : 0 ≤ sint.Z B := by unfold B; word
  have hk : 0 ≤ sint.Z k ∧ sint.nat k = sint.nat B - 1 := by unfold k; word
  let lo := us.take (sint.nat a.len)
  let hi := us.drop (sint.nat a.len)
  have ll : lo.length = sint.nat a.len := by unfold lo; rw [List.length_take]; word
  have ht : lo.length = vs.length + sint.nat m := by unfold m; word
  have hmq : sint.nat m ≤ qs.length := by
    have hw := room
    unfold divisionRoom at hw
    have l := normalized_fits lo _ an (show natValue lo < radix (vs.length + qs.length) by
      unfold lo; rw [av]; have := natValue_nonneg us; omega)
    omega
  have cover := hc qs us
  unfold covers at cover
  icases cover $$ [$HF $Hq $Hu $Hv] with ⟨%ws, Hs, Hframe⟩
  ihave Htop : (stackTop p s : IProp GF) $$ [Hp Hcap]
  · unfold stackTop; iframe
  wp_apply wp_nat p s ws (B + W64 1) (by word) (by word) $$ [$Htop $Hs]
    as %t ⟨%ts, %sb, Ht, -, %hts, Htop, Hs, Hextra⟩
  icases Hframe $$ Hs with ⟨HF, Hq, Hu, Hv⟩
  icases (ownSlice_split_all a.len u _ us ⟨a0, al⟩).1 $$ Hu with ⟨Hlo, Hhi⟩
  rw [← ae]
  let G := iprop(F ∗ slice.slice u w64 a.len u.len ↦* hi)
  have hc' := hc.prefix a hi ae ⟨a0, al⟩
  ihave HG : G $$ [HF Hhi]
  · unfold G; iframe
  ihave HI : (∃ (j : w64) (out rs buf : List w64),
      "j" ∷ j_ptr ↦ j ∗ "Hq" ∷ q ↦* out ∗ "Hu" ∷ a ↦* rs ∗ "Ht" ∷ t ↦* buf ∗
      "Hp" ∷ stackAfter p sb ∗ "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z m ∧
        WideState us vs out rs (sint.nat j)⌝ : IProp GF) $$ [j Hq Hlo Ht Htop]
  · iexists m, qs, lo, ts
    iframe
    isplitl [Htop]
    · unfold stackAfter; ileft; iframe
    ipureintro
    refine ⟨hm, Int.le_refl _, ⟨?_, ?_⟩⟩
    · rw [hz, Int.zero_mul, Int.zero_add]; exact av.symm
    rw [← ht]; exact natValue_lt_radix _
  wp_for HI
  wp_if_destruct
  all_goals
    ihave %lt := ownSlice_len $$ Ht
    ihave %lr := ownSlice_len $$ Hu
    ihave %lo' := ownSlice_len $$ Hq
    ihave %wa := ownSlice_wf $$ Hu
    have htl := hts.1
    have hb : buf.length = sint.nat B + 1 := by word
    have hrl : rs.length = vs.length + sint.nat m := by omega
    have st := Hj.2.2
    have ho : out.length = qs.length := by omega
    have frame := hc'.push sb t out
    let A := iprop(stackExtra s sb t ∗ G ∗ q ↦* out)
    ihave HA : A $$ [Hextra HG Hq]
    · unfold A; iframe
  focus
    change sint.Z B < sint.Z j at Hif
    let d := j-B
    have hd : 0 ≤ sint.Z d ∧ sint.Z d ≤ sint.Z a.len := by unfold d; word
    have hj : sint.nat j = sint.nat d + sint.nat B := by unfold d; word
    rw [ite_eq_left (by word)]
    wp_auto
    let w := slice.slice a w64 d a.len
    let win := rs.drop (sint.nat d)
    let pref := rs.take (sint.nat d)
    have lpre : pref.length = sint.nat d := by unfold pref; rw [List.length_take]; word
    have wl : sint.Z w.len = sint.Z a.len - sint.Z d := by
      change sint.Z (a.len-d) = _; word
    let J := iprop(A ∗ slice.slice a w64 (W64 0) d ↦* pref)
    have fr := frame.suffix d pref hd lpre
    icases (ownSlice_split_all d a _ rs hd).1 $$ Hu with ⟨Hpre, Hw⟩
    ihave HJ : J $$ [HA Hpre]
    · unfold J; iframe
    have winb := st.window (sint.nat d) (sint.nat B) hj
  rotate_left
  focus
    change ¬ sint.Z B < sint.Z j at Hif
    let w := a
    let win := rs
    let J := A
    have fr := frame
    irename Hu => Hw
    irename HA => HJ
    have winb : natValue win < radix (vs.length + sint.nat B) :=
      Int.lt_of_lt_of_le st.bound (radix_mono (by word))
  all_goals
    wp_apply wp_slice_clear $$ Ht as Ht
  focus
    have hwu : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z w.len := by unfold w; word
    rw [ite_eq_left (And.intro hk.1 (And.intro hwu.2 wa.2))]
    wp_auto
    wp_apply wp_norm_suffix wp_norm w win k hwu $$ Hw as %e ⟨Hw, %he⟩
    let endAt := k + e.len
    have hew : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z endAt ∧ sint.Z endAt ≤ sint.Z w.len :=
      ⟨hk.1, he.2.1, he.2.2.1⟩
    have hcut := he.2.2.2
  rotate_left
  focus
    let endAt := B + v.len
    have hew : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z endAt ∧ sint.Z endAt ≤ sint.Z w.len := by
      unfold endAt; word
    ihave %ww := ownSlice_wf $$ Hw
    have hcap' : sint.Z endAt ≤ sint.Z w.cap := Int.le_trans hew.2.2 ww.2
    change sint.Z endAt ≤ sint.Z (a.cap - d) at hcap'
    rw [ite_eq_left (And.intro hk.1 (And.intro hew.2.1 hcap'))]
    wp_auto
    have hcut : natValue (subslice (sint.nat k) (sint.nat endAt) win) =
        natValue (win.drop (sint.nat k)) := by
      rw [show sint.nat endAt = vs.length + sint.nat B by unfold endAt; word]
      exact st.cropped _ _ _ hj (by omega)
  all_goals
    rw [ite_eq_left (show 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z v.len ∧ sint.Z v.len ≤ sint.Z v.cap by word)]
    wp_auto
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    try rw [he.1]
    have hzero : natValue (List.replicate buf.length (zero_val w64)) = 0 := natValue_pad [] _
    wp_apply wp_guess step p sb J t w v (List.replicate buf.length (zero_val w64)) win vs dq (depth + W64 1) k endAt (sint.nat B)
      h40 hn hv hcap hB hk.2 hew (by rw [List.length_replicate]; exact hb) hzero winb hcut fr
      $$ [$Hp $HJ $Ht $Hw $Hv] as ⟨%guess, %rem, Hp, HJ, Ht, Hw, Hv, %est⟩
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    wp_apply wp_norm t guess _ $$ Ht as %qhat ⟨Ht, %hguess⟩

  focus
    wp_apply wp_save_after wp_save p sb $$ Hp as Hp
  all_goals
    have cov := fr guess rem
    ihave HH : (J ∗ t ↦* guess ∗ w ↦* rem ∗ v ↦*{dq} vs : IProp GF) $$ [HJ Ht Hw Hv]
    · iframe
    wp_apply wp_push_after wp_nat p sb _ (W64 3 * v.len) (by word) (by word) cov
      $$ [$Hp $HH] as %prod ⟨%ps, %sc, Hprod, %hprod, Hp, Hext, HJ, Ht, Hw, Hv⟩
    ihave %lp := ownSlice_len $$ Hprod
    ihave %lg := ownSlice_len $$ Ht
    wp_apply wp_slice_clear $$ Hprod as Hprod
    rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z k ∧ sint.Z k ≤ sint.Z v.cap by word)]
    wp_auto
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    have prodlen := hprod.1
    rw [show zero_val w64 = W64 0 from rfl]
    wp_apply wp_trial_product mul p sb sc J prod t qhat w v ps.length guess rem vs dq k
      (sint.nat B) (natValue win) (hprod.2.trans hprod.1.symm) (hts.2.1.trans hts.1.symm)
      hcap hguess hk.1 hk.2 (by word) (by word) hB (by omega) est fr
      $$ [$Hp $Hext $HJ $Hprod $Ht $Hw $Hv] as %pr ⟨%ps', Hp, Hext, HJ, Hprod, Ht, Hw, Hv, %hp⟩

  focus
    let last := false
    let ptr := uu_ptr
    irename uu => winptr
  rotate_left
  focus
    let last := true
    let ptr := u_ptr
    irename u => winptr
  all_goals
    ihave %lrem := ownSlice_len $$ Hw
    have lwin : win.length = rem.length := by
      first
      | unfold win w at *; omega
      | rw [lrem.1]; change (rs.drop (sint.nat d)).length = sint.nat (a.len-d)
        rw [List.length_drop]; word
    have htq := hguess.1
    have cut := ownSlice_split_all (GF := GF) qhat.len t (DFrac.own 1) guess
      ⟨hguess.2.1, hguess.2.2.1⟩
    rw [← htq] at cut
    icases cut.1 $$ Ht with ⟨Hqt, HqtTail⟩
    let D := radix (sint.nat k) * natValue (vs.drop (sint.nat k))
    let L := natValue (vs.take (sint.nat k))
    have kw : sint.Z k ≤ sint.Z w.len := Int.le_trans hew.2.1 hew.2.2
    have hbound : natValue win < radix rem.length := by rw [← lwin]; exact natValue_lt_radix _
    have pk : sint.Z k ≤ sint.Z prod.len := by rw [prodlen]; word
    wp_bind (App (App (App (Val doFor) _) _) _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ptr ↦ w ∗ v_ptr ↦ v ∗
        qhat_ptr ↦ qhat ∗ qhatv_ptr ↦ pr ∗ v ↦*{dq} vs ∗ ∃ (ds low rr tail : List w64),
          qhat ↦* ds ∗ pr ↦* low ∗ w ↦* rr ∗ slice.slice prod w64 pr.len prod.len ↦* tail ∗
          ⌜Correction (natValue win) D L 1 ds low rr ∧ natValue low ≤ natValue rr⌝)))
      $$ [i winptr v qhat qhatv s Hw Hv Hqt Hprod]
    · have loop := wp_correctionLoop wp_norm wp_cmp wp_subVW wp_subVV wp_addTo last i_ptr ptr v_ptr
        qhat_ptr qhatv_ptr s_ptr w v qhat prod pr rem vs _ ps' dq k (natValue win) _ hv
        ⟨hk.1, by omega⟩ kw hbound hp.1 pk hp.2
      simp only [correctionLoop, last, Bool.false_eq_true, ↓reduceIte] at loop
      iapply loop $$ Hpkg i winptr v qhat qhatv s Hw Hv Hqt Hprod
    iintro %ret ⟨%hexe, winptr, v, qhat, qhatv, Hv, %ds, %low, %rr, %tail, Hqt, Hlow, Hw, Htail, %hcorr⟩
    subst ret
    wp_auto
  all_goals
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    wp_apply wp_norm w rr _ $$ Hw as %a' ⟨Hw, %hrn⟩
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    wp_apply wp_cmp_window wp_cmp pr w a' low rr hcorr.1.compare hrn $$ [$Hlow $Hw] as ⟨Hlow, Hw⟩
    rw [decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z (W64 (natValue low - natValue rr).sign) by
      rw [positive_cmp]; exact Int.not_lt.mpr hcorr.2)]
    wp_auto
    have hfinish := hcorr.1.finish hcorr.2
    ihave %lw := ownSlice_wf $$ Hw
    ihave %lr' := ownSlice_len $$ Hw
    ihave %llow := ownSlice_len $$ Hlow
    have width : 0 ≤ sint.Z pr.len ∧ sint.Z pr.len ≤ sint.Z w.len := by
      have := hfinish.1; word
    have bound : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z pr.len ∧ sint.Z pr.len ≤ sint.Z w.cap := by
      word
    rw [ite_eq_left bound]
    wp_auto
    rw [ite_eq_left bound]
    wp_auto
    wp_apply wp_sub_prefix wp_subVV w pr rr low _ pr.len rfl hfinish.1 hcorr.2
      $$ [$Hw $Hlow] as %c ⟨%diff, Hw, Hlow, %hc'⟩
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ ptr ↦ w ∗
        c_ptr ↦ (if last then W64 0 else c) ∗ ∃ rem' : List w64,
          w ↦* rem' ∗ ⌜natValue rem' = natValue rr - natValue low⌝)))
      $$ [winptr c qhatv Hw]
    · wp_if_destruct
      · rw [ite_eq_left (by word)]
        wp_auto
        rw [ite_eq_left (by word)]
        wp_auto
        wp_apply wp_sub_suffix wp_subVW w diff pr.len c _ width hc'
          $$ [$Hw] as ⟨%rem', Hw, %hval⟩
        simp only [last, Bool.false_eq_true, ↓reduceIte]
        iframe
        ipureintro; simp [hval]
      have hz : c = W64 0 := by word
      rw [hz]
      simp only [ite_self]
      iframe
      ipureintro; simp [hc'.finish hz]
    iintro %ret ⟨%hex, winptr, c, %rem', Hw, %hval⟩
    subst ret
    simp only [last, Bool.false_eq_true, ↓reduceIte]
    wp_auto
    have hsplit : D+L = natValue vs := by
      rw [Int.add_comm]; exact (split_value vs _ (by omega)).symm
    rw [hsplit, ← hval] at hfinish
    ihave %ld := ownSlice_len $$ Hqt
    have joinP := combine_words (GF := GF) prod pr.len low tail llow.1 hp.1.bounds
    rw [← hp.1.prefix_eq] at joinP
    ihave Hprod := joinP $$ [$Hlow $Htail]
    ihave Hrel := release_extension sb sc prod (low ++ tail) $$ [$Hext $Hprod]
    have joinQ := combine_words (GF := GF) t qhat.len ds (guess.drop (sint.nat qhat.len))
      ld.1 ⟨hguess.2.1,hguess.2.2.1⟩
    rw [← htq] at joinQ
    have room' : divisionRoom vs.length out.length (natValue us) := by rw [ho]; exact room
  · icases HJ with ⟨Hextra, HG, Hq⟩
    rw (occs := .pos [2]) [method_unfold]
    wp_auto
    wp_apply wp_norm qhat ds _ $$ Hqt as %norm ⟨Hqt, %hnorm⟩
    have nq := ownSlice_split_all (GF := GF) norm.len qhat (DFrac.own 1) ds
      ⟨hnorm.2.1,hnorm.2.2.1⟩
    rw [← hnorm.1] at nq
    icases nq.1 $$ Hqt with ⟨Hdigit,Hrest⟩
    have fit := st.accumulate_fits 0 (by omega) (natValue ds) (natValue rem')
      (natValue_nonneg _) (by rw [List.drop_zero]; exact hfinish.2.1) (room'.fits hv)
    rw [show radix 0=1 from rfl, Int.one_mul] at fit
    have lfit := normalized_fits _ out.length hnorm.2.2.2.1 (by
      rw [hnorm.2.2.2.2]; have := natValue_nonneg out; omega)
    wp_apply wp_addTo q norm out _ _ lfit $$ [$Hq $Hdigit] as ⟨%result,Hq,Hdigit,%hcarr⟩
    obtain ⟨carry,hval'⟩ := hcarr
    ihave %len := ownSlice_len $$ Hq
    rw [hnorm.2.2.2.2] at hval'
    have add := no_carry result carry _ (by rw [len.1,← lo'.1];exact fit) hval'
    ihave Hqt := nq.2 $$ [$Hdigit $Hrest]
    ihave Ht := joinQ $$ [$Hqt $HqtTail]
    ihave Hrel0 := release_extra s sb t _ $$ [$Hextra $Ht]
    ihave Hrelease := stackRelease.trans s sb sc $$ [$Hrel0 $Hrel]
    wp_apply wp_release wp_restore p s sc $$ [$Hp $Hrelease] as Hp
    icases HG with ⟨HF,Hhi⟩
    ihave %lrend := ownSlice_len $$ Hw
    have hjoin := combine_words (GF:=GF) u a.len rem' hi lrend.1 ⟨a0,al⟩
    rw [← ae] at hjoin
    ihave Hu := hjoin $$ [$Hw $Hhi]
    iapply HΦ
    iexists result, rem' ++ hi
    iframe
    ipureintro
    rw [natValue_append, show natValue hi = 0 from zero_suffix us _ av, Int.mul_zero,
      Int.add_zero, add, Int.add_mul, Int.add_assoc]
    exact ⟨by rw [← hfinish.2.1]; exact st.value, hfinish.2.2⟩
  icases HJ with ⟨⟨Hextra, HG, Hq⟩, Hpre⟩
  ihave %wq := ownSlice_wf $$ Hq
  have hdq : 0 ≤ sint.Z d ∧ sint.Z d ≤ sint.Z q.len ∧ sint.Z q.len ≤ sint.Z q.cap := by word
  rw [ite_eq_left hdq]
  wp_auto
  have est' := est
  rw [← hguess.2.2.2.2] at est'
  have hlen : ds.length = (guess.take (sint.nat qhat.len)).length := by
    rw [ld.1, List.length_take, Nat.min_eq_left (by word)]
  wp_apply wp_add_window wp_addTo q qhat us vs out rs (guess.take (sint.nat qhat.len))
    ds rem' (sint.nat j) d _ hv st room' ⟨hd.1, by word, by word⟩ est' hguess.2.2.2.1
    hlen hfinish.2.1 hfinish.2.2 $$ [$Hq $Hqt] as ⟨%out', Hq, Hqt, %hnext⟩
  ihave Ht := joinQ $$ [$Hqt $HqtTail]
  ihave Hu := combine_words a d pref rem' lpre hd $$ [$Hpre $Hw]
  wp_apply wp_release wp_restore p sb sc $$ [$Hp $Hrel] as Hp
  wp_for_post
  iframe
  iexists d, out', pref ++ rem', ds ++ (guess.drop (sint.nat qhat.len))
  iframe
  ipureintro
  exact ⟨hd.1, by word, hnext⟩

/-- A bound on the smaller multiplication operand suffices for division
with divisors up to twice that bound plus three words. -/
theorem wp_divRecursiveStep_up_to {M : Nat}
    (mul : paddedMul (GF := GF) (hG := hG) M)
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG))
    (wp_cmp : math.big.nat.cmp.spec (GF := GF) (hG := hG))
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_subVW : math.big.subVW.spec (GF := GF) (hG := hG))
    (wp_subVV : math.big.subVV.spec (GF := GF) (hG := hG))
    (wp_addTo : math.big.addTo.spec (GF := GF) (hG := hG))
    (wp_divBasic : nat.divBasic.spec (GF := GF) (hG := hG)) :
    ∀ N, N ≤ 2*M+3 → divisionStep (GF := GF) (hG := hG) N := by
  intro N
  induction N with
  | zero =>
    intro _ p s F q u v qs us vs dq depth hn
    exact wp_divRecursiveStep_small wp_norm wp_divBasic p s F q u v qs us vs dq depth (by omega)
  | succ N ih =>
    intro h
    exact wp_divRecursiveStep_succ (ih (by omega)) mul h wp_norm wp_cmp wp_save wp_restore
      wp_nat wp_subVW wp_subVV wp_addTo wp_divBasic

end Perennial.math.big
