/-
The proof of `math/big.nat.divBasic`.
-/
module

public import Perennial.Spec.math.big.nat__divBasic
public import Perennial.Spec.math.big.stack__save
public import Perennial.Spec.math.big.stack__nat
public import Perennial.Spec.math.big.stack__restore
public import Perennial.Spec.math.big.reciprocalWord
public import Perennial.Spec.math.big.divWW
public import Perennial.Spec.math.big.mulWW
public import Perennial.Spec.math.big.greaterThan
public import Perennial.Spec.math.big.mulAddVWW
public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.addVV
public import Perennial.Proof.math.big.TrialSubtract
public import Perennial.Proof.math.big.LeftShift

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem math.big.nat.divBasic.wp_proof
    (wp_save : math.big.stack.save.spec (GF := GF) (hG := hG))
    (wp_nat : math.big.stack.nat.spec (GF := GF) (hG := hG))
    (wp_restore : math.big.stack.restore.spec (GF := GF) (hG := hG))
    (wp_reciprocalWord : math.big.reciprocalWord.spec (GF := GF) (hG := hG))
    (wp_divWW : math.big.divWW.spec (GF := GF) (hG := hG))
    (wp_mulWW : math.big.mulWW.spec (GF := GF) (hG := hG))
    (wp_greaterThan : math.big.greaterThan.spec (GF := GF) (hG := hG))
    (wp_mulAddVWW : math.big.mulAddVWW.spec (GF := GF) (hG := hG))
    (wp_subVV : math.big.subVV.spec (GF := GF) (hG := hG))
    (wp_addVV : math.big.addVV.spec (GF := GF) (hG := hG)) :
    math.big.nat.divBasic.spec (GF := GF) (hG := hG) :=
    fun p s F q u v qs us vs dq hv hlen hfit hzero hcover => by
  wp_start as ⟨Hp, HF, Hq, Hu, Hv⟩
  ihave %lq := ownSlice_len $$ Hq
  ihave %lu := ownSlice_len $$ Hu
  ihave %lv := ownSlice_len $$ Hv
  ihave %bu := words_bound $$ Hu
  ihave %bv := words_bound $$ Hv
  unfold maxAddr at bu bv
  have hn := hv.1
  have ha := hv.2
  let a := wordAt vs (vs.length-1)
  let b := wordAt vs (vs.length-2)
  let m := u.len - v.len
  wp_apply wp_with_defer as %defer Hdefer
  iunfold stackTop at Hp
  icases Hp with ⟨Hp, Hcap⟩
  wp_apply wp_save p s $$ Hp as Hp
  unfold covers at hcover
  icases hcover $$ [$HF $Hq $Hu $Hv] with ⟨%ws, Hs, Hframe⟩
  ihave Htop : (stackTop p s : IProp GF) $$ [Hp Hcap]
  · unfold stackTop; iframe
  wp_apply wp_nat p s ws (v.len + W64 1) (by word) (by word) $$ [$Htop $Hs]
    as %z ⟨%zs, %sb, Hz, -, %hz, Htop, Hs, Hextra⟩
  icases Hframe $$ Hs with ⟨HF, Hq, Hu, Hv⟩
  have lz := hz.1
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index v (sint.Z (v.len - W64 1)) vs dq a (by word) $$ [Hv] as Hv
  · iframe; ipureintro
    rw [show (sint.Z (v.len - W64 1)).toNat = vs.length-1 by word]
    unfold a; rw [wordAt_eq _ _ (by omega)]; exact List.getElem?_eq_getElem _
  wp_apply wp_reciprocalWord a (by unfold a; omega) as %recip %hrec
  irename «rec» => Hrec
  ihave HI : (∃ (i h : w64) (out rs ts : List w64),
      "j" ∷ j_ptr ↦ i ∗ "ujn" ∷ ujn_ptr ↦ h ∗ "Hq" ∷ q ↦* out ∗ "Hu" ∷ u ↦* rs ∗
      "Hz" ∷ z ↦* ts ∗ "%Hi" ∷ ⌜sint.Z i ≤ sint.Z m ∧
        DivisionState us vs out rs (sint.nat (i + W64 1)) h⌝ : IProp GF) $$ [j ujn Hq Hu Hz]
  · iexists m, W64 0, qs, us, zs
    iframe
    ipureintro
    rw [show sint.nat (m + W64 1) = us.length + 1 - vs.length by unfold m; word]
    exact ⟨Int.le_refl _, division_start us vs qs hv hzero⟩
  wp_for HI
  wp_if_destruct
  rotate_left
  · have he := Hi.2
    rw [show sint.nat (i + W64 1) = 0 by word] at he
    ihave Hb : (stackAfter p sb : IProp GF) $$ [Htop]
    · unfold stackAfter; ileft; iexact Htop
    wp_apply wp_pop wp_restore p s sb z ts $$ [$Hb $Hextra $Hz] as Hp
    iapply HΦ
    iexists out, rs
    iframe
    ipureintro
    have eq := he.eqn
    have hr := he.small
    rw [List.drop_zero, show radix 0 = 1 from rfl, Int.one_mul, Int.add_comm] at eq
    exact ⟨eq, by simpa using hr⟩
  let j := sint.nat i
  have hi := Hi.1
  have st := Hi.2
  rw [show sint.nat (i + W64 1) = j+1 by unfold j m at *; word] at st
  have win := st.window hv
  ihave %lr := ownSlice_len $$ Hu
  ihave %lo := ownSlice_len $$ Hq
  ihave %lt := ownSlice_len $$ Hz
  have hj : 0 ≤ sint.Z i ∧ sint.Z i + sint.Z v.len ≤ sint.Z u.len := by unfold m at hi; word
  have hjn : j + vs.length ≤ rs.length := by unfold j; word
  let l := wordAt rs (j+vs.length-1)
  let t := wordAt rs (j+vs.length-2)
  -- Refine the estimate using the next word of each operand.
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      ujn_ptr ↦ h ∗ j_ptr ↦ i ∗ n_ptr ↦ v.len ∗ u_ptr ↦ u ∗ v_ptr ↦ v ∗ vn1_ptr ↦ a ∗ rec_ptr ↦ recip ∗
      v ↦*{dq} vs ∗ u ↦* rs ∗ ∃ g : w64, qhat_ptr ↦ g ∗
        ⌜(h = a ∧ g = W64 18446744073709551615) ∨ trialDigit h l t a b g⌝)))
    $$ [j n u v vn1 Hrec Hv Hu qhat ujn]
  · wp_if_destruct
    rotate_left
    · rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index u (sint.Z (i + v.len - W64 1)) rs _ l (by word) $$ [Hu] as Hu
      · iframe; ipureintro
        rw [show (sint.Z (i + v.len - W64 1)).toNat = j+vs.length-1 by unfold j; word]
        unfold l; rw [wordAt_eq _ _ (by omega)]; exact List.getElem?_eq_getElem _
      have hlt : uint.Z h < uint.Z a := by
        have hh : uint.Z h ≤ uint.Z a := win.high
        word
      wp_apply wp_divWW h l a recip hlt hrec as %g %r %hgr
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index v (sint.Z (v.len - W64 2)) vs dq b (by word) $$ [Hv] as Hv
      · iframe; ipureintro
        rw [show (sint.Z (v.len - W64 2)).toNat = vs.length-2 by word]
        unfold b; rw [wordAt_eq _ _ (by omega)]; exact List.getElem?_eq_getElem _
      wp_apply wp_mulWW g b as %x₁ %x₂ %hex
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index u (sint.Z (i + v.len - W64 2)) rs _ t (by word) $$ [Hu] as Hu
      · iframe; ipureintro
        rw [show (sint.Z (i + v.len - W64 2)).toNat = j+vs.length-2 by unfold j; word]
        unfold t; rw [wordAt_eq _ _ (by omega)]; exact List.getElem?_eq_getElem _
      ihave HG : (∃ (g' r' hi' lo' : w64),
          "qhat" ∷ qhat_ptr ↦ g' ∗ "rhat" ∷ rhat_ptr ↦ r' ∗
          "x1" ∷ x1_ptr ↦ hi' ∗ "x2" ∷ x2_ptr ↦ lo' ∗
          "%Hg" ∷ ⌜refining h l t a b g' r' ∧ topTwo hi' lo' = uint.Z g' * uint.Z b⌝ :
          IProp GF) $$ [qhat rhat x1 x2]
      · iexists g, r, x₁, x₂
        iframe; ipureintro
        exact ⟨refining_start _ _ _ _ _ _ _ hgr.1 hgr.2, by unfold topTwo; omega⟩
      wp_for HG
      wp_apply wp_greaterThan hi' lo' r' t
      cleanup_bool_decide
      wp_if_destruct
      · have hg : topTwo r' t < uint.Z g' * uint.Z b := by rw [← Hg.2]; exact Hif
        wp_if_destruct
        · wp_for_post
          iframe
          ipureintro; exact ⟨rfl, .inr (Hg.1.overflow ha hg Hif)⟩
        wp_apply wp_mulWW (g' - W64 1) b as %y₁ %y₂ %hey
        wp_for_post
        iframe
        iexists g' - W64 1, r' + a, y₁, y₂
        iframe; ipureintro
        exact ⟨Hg.1.next hg Hif, by unfold topTwo; omega⟩
      have hg : ¬topTwo r' t < uint.Z g' * uint.Z b := by rw [← Hg.2]; exact Hif
      iframe
      ipureintro; exact .inr (Hg.1.finish ha hg)
    iframe
    ipureintro; exact .inl ⟨Hif, rfl⟩
  iintro %ret ⟨%hret, ujn, j, n, u, v, vn1, Hrec, Hv, Hu, %g, qhat, %hg⟩
  subst ret
  wp_auto
  -- The product needs at most n words in the first iteration, when
  -- the extra high word exists only in the loop invariant.
  have bound := win.bound g hg
  have hzcap := hz.2.1
  have lt' : ts.length = vs.length + 1 := by word
  rw [ite_eq_left (by word)]
  wp_auto
  let zl := slice.slice z w64 (W64 0) v.len
  let low := ts.take (sint.nat v.len)
  have ll : low.length = vs.length := by unfold low; rw [List.length_take]; omega
  icases (ownSlice_split_all v.len z _ ts ⟨by word, by word⟩).1 $$ Hz with ⟨Hz, Hlast⟩
  ihave %hne := words_ne zl v low vs dq (by omega) (by omega) $$ [$Hz $Hv]
  have hmul := wp_mulAddVWW zl v low vs dq g (W64 0) (slice_prefix_len _ _).1.symm
    (fun h => absurd h hne)
  simp only [otherWords, ite_eq_right hne] at hmul
  wp_apply hmul $$ [$Hz $Hv] as %c ⟨%prod, Hz, Hv, %hp⟩
  ihave %lp := ownSlice_len $$ Hz
  have lp' : prod.length = vs.length := by rw [lp.1, (slice_prefix_len _ _).1, ← lv.1]
  ihave Hz := combine_words z v.len prod _ (by omega) ⟨by word, by word⟩ $$ [$Hz $Hlast]
  rw [ite_eq_left (by word)]
  wp_apply wp_store_slice_index z (sint.Z v.len) _ c $$ [Hz] as Hz
  · iframe; ipureintro; rw [List.length_append, List.length_drop]; word
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp
    (show (ts.drop (sint.nat v.len)).length = 1 by rw [List.length_drop]; omega)
  rw [hw, show (sint.Z v.len).toNat = prod.length by word, List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self,
    show [w].set 0 c = [c] from rfl]
  have hprod : natValue (prod ++ [c]) = uint.Z g * natValue vs := by
    rw [show uint.Z (W64 0) = 0 from rfl, Int.add_zero, ll] at hp
    rw [natValue_snoc, lp', Int.mul_comm (uint.Z g)]; exact hp
  have hm : sint.Z (i + z.len) = sint.Z i + sint.Z v.len + 1 := by word
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ n_ptr ↦ v.len ∗
      qhatv_ptr ↦ z ∗ z ↦* (prod ++ [c]) ∗ ∃ width : w64, qhl_ptr ↦ width ∗
      ⌜(width = v.len ∧ j + vs.length = rs.length ∧ c = W64 0) ∨
        (width = z.len ∧ j + vs.length < rs.length)⌝))) $$ [n qhatv Hz qhl]
  · wp_if_destruct
    · have hj' : j + vs.length = rs.length := by unfold j; word
      have he := st.high
      rw [show j+1+vs.length-1 = rs.length by omega, List.drop_length, natValue] at he
      have hg1 := bound.2.2 (by word)
      have hc : c = W64 0 := by
        have h₁ := natValue_lt_radix vs
        have h₂ := natValue_nonneg prod
        have h₃ := Int.mul_le_mul_of_nonneg_right hg1 (natValue_nonneg vs)
        rw [natValue_snoc, lp'] at hprod
        by_cases hc : c = W64 0
        · exact hc
        have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ uint.Z c by word) (Int.le_of_lt (radix_pos vs.length))
        omega
      rw [ite_eq_left (by word)]
      wp_apply wp_load_slice_index z (sint.Z v.len) (prod ++ [c]) _ c (by word) $$ [Hz] as Hz
      · iframe; ipureintro
        rw [show (sint.Z v.len).toNat = prod.length by word]; simp
      rw [decide_eq_true hc]
      wp_auto
      iframe
      ipureintro
      exact ⟨rfl, .inl ⟨by word, hj', hc⟩⟩
    iframe
    ipureintro
    exact .inr ⟨rfl, by unfold j; word⟩
  iintro %ret ⟨%hret, n, qhatv, Hz, %width, qhl, %hwid⟩
  subst ret
  wp_auto
  let k := sint.nat width
  let sec := slice.slice u w64 i (i + width)
  let ps := slice.slice z w64 (W64 0) width
  have hwidth : vs.length ≤ k ∧ k ≤ vs.length + 1 ∧ j + k ≤ rs.length ∧
      (k = vs.length + 1 ∨ j+k = rs.length) := by
    unfold k j; rcases hwid with ⟨rfl, he, -⟩ | ⟨rfl, he⟩ <;> unfold j at he <;> word
  have hwz : 0 ≤ sint.Z width ∧ sint.Z width ≤ sint.Z z.len := by
    rcases hwid with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> word
  have hbounds : 0 ≤ sint.Z i ∧ sint.Z i ≤ sint.Z (i+width) ∧ sint.Z (i+width) ≤ sint.Z u.len := by
    unfold k j at hwidth; word
  have hidx : sint.nat (i+width) = j + k := by unfold j k; word
  have hsec : sec.len = width := by change i+width-i = width; word
  have htake : natValue ((prod ++ [c]).take k) = uint.Z g * natValue vs := by
    rcases hwid with ⟨rfl, -, hc⟩ | ⟨rfl, -⟩
    · rw [List.take_left' (show prod.length = k by unfold k; omega)]
      rw [natValue_snoc, hc, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.add_zero] at hprod
      exact hprod
    rw [List.take_of_length_le (by rw [List.length_append, List.length_singleton]; unfold k; word)]
    exact hprod
  ihave %wu := ownSlice_wf $$ Hu
  icases (ownSlice_slice i (i+width) u _ rs hbounds).1 $$ Hu with ⟨Hpre, Hsec, Hpost⟩
  icases (ownSlice_split_all width z _ (prod ++ [c]) hwz).1 $$ Hz with ⟨Hprod, Htail⟩
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  rw [ite_eq_left (by word)]
  wp_apply wp_inplace_subVV wp_subVV sec ps _ _ (DFrac.own 1)
    (by rw [hsec]; exact (slice_prefix_len _ _).1)
    $$ [$Hsec $Hprod] as %borrow ⟨%ds, Hsec, Hprod, %hd⟩
  ihave Hz := (ownSlice_split_all width z _ (prod ++ [c]) hwz).2 $$ [$Hprod $Htail]
  ihave %ld := ownSlice_len $$ Hsec
  have ld' : ds.length = k := by rw [ld.1, hsec]
  -- A borrow means that the estimate is high by exactly one. Add back
  -- the divisor and propagate the carry if the high word is explicit.
  have diff : TrialDifference (natValue (rs.drop j)) vs ds g borrow := by
    refine ⟨natValue_nonneg _, bound.1, bound.2.1, hd.1, ?_⟩
    rw [hidx, (st.section_value hwidth.2.2.2).2, htake] at hd
    exact hd.2
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗
      j_ptr ↦ i ∗ n_ptr ↦ v.len ∗ u_ptr ↦ u ∗ v_ptr ↦ v ∗ v ↦*{dq} vs ∗
      ∃ (digit : w64) (res : List w64), qhat_ptr ↦ digit ∗ sec ↦* res ∗
        ⌜natValue (rs.drop j) = uint.Z digit * natValue vs + natValue res ∧
          natValue res < natValue vs⌝))) $$ [j n u v Hv qhat Hsec qhl]
  · wp_if_destruct
    · iframe
      ipureintro; exact diff.exact_digit rfl
    have hc := Hif
    let base := slice.slice u w64 i (i+v.len)
    have hbase : slice.slice sec w64 (W64 0) v.len = base := by
      unfold sec base
      rw [slice_slice _ _ _ _ _ (by word), show i + W64 0 = i by word]
    have hsplit : 0 ≤ sint.Z v.len ∧ sint.Z v.len ≤ sint.Z sec.len := by
      rw [hsec]; unfold k at hwidth; word
    icases (ownSlice_split_all v.len sec _ ds hsplit).1 $$ Hsec with ⟨Hlo, Hhi⟩
    rw [hbase]
    have hbl : base.len = v.len := by change i+v.len-i = _; word
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (by word)]
    wp_auto
    wp_apply wp_inplace_addVV wp_addVV base v _ vs dq hbl.symm (by rw [hbl]; word)
      $$ [$Hlo $Hv] as %f ⟨%ys, Hlo, Hv, %hf⟩
    ihave %ly := ownSlice_len $$ Hlo
    have ly' : ys.length = vs.length := by rw [ly.1, hbl, ← lv.1]
    wp_if_destruct
    · have hk : k = vs.length+1 := by unfold k at *; word
      have hlt : sint.Z (i+v.len) < sint.Z u.len := by unfold j at *; word
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
        (show (ds.drop (sint.nat v.len)).length = 1 by rw [List.length_drop]; omega)
      let tail := slice.slice sec w64 v.len sec.len
      have hptr : sliceIndexRef w64 (sint.Z (i+v.len)) u = sliceIndexRef w64 0 tail := by
        unfold tail sec
        rw [slice_slice _ _ _ _ _ (by word)]
        simp only [sliceIndexRef, slice.slice, go.arrayIndexRef_0]
      rw [hx, ite_eq_left (by word), hptr]
      wp_auto
      rw [ite_eq_left (by word), hptr]
      wp_apply wp_load_slice_index tail 0 [x] _ x (by decide) $$ [Hhi] as Hhi
      · iframe; ipureintro; rfl
      wp_auto
      wp_apply wp_store_slice_index tail 0 [x] (x + f) $$ [Hhi] as Hhi
      · iframe; ipureintro; simp
      have he : ds = ds.take (sint.nat v.len) ++ [x] := by rw [← hx, List.take_append_drop]
      have hlow : (ds.take (sint.nat v.len)).length = vs.length := by rw [List.length_take]; omega
      rw [ly'] at hf
      have hres := diff.long hc _ ys x f he hlow ly' hf.2
      rw [← hbase, show [x].set (Int.toNat 0) (x + f) = [x + f] from rfl]
      unfold tail
      ihave Hs := combine_words sec v.len ys [x+f] (by omega) hsplit $$ [$Hlo $Hhi]
      iframe
      ipureintro; exact ⟨rfl, hres⟩
    have hk : k = vs.length := by unfold k at *; word
    have he : ds.take (sint.nat v.len) = ds := List.take_of_length_le (by omega)
    rw [he, show ys.length = ds.length by omega] at hf
    have hres := diff.short hc ys f (by omega) hf.1 hf.2
    have hbase' : base = sec := by
      have hh : width = v.len := by unfold k at *; word
      unfold base sec; rw [hh]
    rw [hbase']
    iframe
    ipureintro; exact hres
  iintro %ret ⟨%hret, j, n, u, v, Hv, %digit, %res, qhat, Hsec, %hres⟩
  subst ret
  wp_auto
  ihave %llen := ownSlice_len $$ Hsec
  have lres : res.length = k := by rw [llen.1, hsec]
  have lpre : (rs.take j).length = j := by rw [List.length_take, Nat.min_eq_left (by omega)]
  ihave Hu := join_window u i (i+width) (rs.take j) res _ hbounds lpre
    (by rw [lpre, lres, hidx]) $$ [$Hpre $Hsec $Hpost]
  rw [hidx]
  let next := rs.take j ++ res ++ rs.drop (j+k)
  have lnext : next.length = rs.length := by
    unfold next; rw [List.length_append, List.length_append, lpre, lres, List.length_drop]; omega
  have hqj : j ≤ out.length := by unfold j; word
  rw [show qs.length = out.length by word] at hfit
  obtain ⟨hskip, hnext⟩ := st.advance hv (by omega) hqj hfit hwidth.2.2.2 res digit hres.1 hres.2
  let newHigh := wordAt next (j+vs.length-1)
  rw [ite_eq_left (by word)]
  wp_apply wp_load_slice_index u (sint.Z (i + v.len - W64 1)) next _ newHigh (by word) $$ [Hu] as Hu
  · iframe; ipureintro
    rw [show (sint.Z (i + v.len - W64 1)).toNat = j+vs.length-1 by unfold j; word]
    unfold newHigh; rw [wordAt_eq _ _ (by omega)]; exact List.getElem?_eq_getElem _
  -- Only the first digit can fall outside the quotient buffer.
  have hpost : sint.Z (i - W64 1) ≤ sint.Z m ∧
      DivisionState us vs (out.set j digit) next (sint.nat (i-W64 1+W64 1)) newHigh := by
    rw [BitVec.sub_add_cancel]; exact ⟨by word, hnext⟩
  by_cases heq : i = u.len - v.len
  focus
    rw [decide_eq_true heq]
    wp_auto
    by_cases hshort : u.len - v.len = q.len
    · rw [decide_eq_true hshort]
      wp_auto
      have he : j = out.length := by unfold j; word
      rw [decide_eq_true (hskip he)]
      wp_auto
      wp_for_post
      iframe
      iexists i - W64 1, newHigh, out, next, prod ++ [c]
      iframe
      ipureintro
      rw [List.set_eq_of_length_le (Nat.le_of_eq he.symm)] at hpost
      exact hpost
    rw [decide_eq_false hshort]
    wp_auto
  rotate_left
  focus
    rw [decide_eq_false heq]
    wp_auto
  all_goals
    have hlt : j < out.length := by unfold j; word
    rw [ite_eq_left (by unfold j at hlt; word)]
    wp_apply wp_store_slice_index q (sint.Z i) out digit $$ [Hq] as Hq
    · iframe; ipureintro; unfold j at hlt; word
    wp_for_post
    iframe
    iexists i - W64 1, newHigh, out.set j digit, next, prod ++ [c]
    iframe
    ipureintro
    exact hpost

end proof

end Perennial
