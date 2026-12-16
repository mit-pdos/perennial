/-
The proof of `math/big.nat.montgomery`.
-/
module

public import Perennial.Spec.math.big.nat__montgomery
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Montgomery
public import Perennial.Spec.math.big.subVV
public import Perennial.Spec.math.big.addMulVVWW
public import Perennial.Proof.math.big.Operand
public import Perennial.Proof.math.big.BitUpdate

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

theorem math.big.nat.montgomery.wp_proof
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_addMul : math.big.addMulVVWW.spec (GF := GF) (hG := hG))
    (wp_sub : math.big.subVV.spec (GF := GF) (hG := hG)) :
    math.big.nat.montgomery.spec (GF := GF) (hG := hG) :=
    fun s x y m ws xs ys ms dx dy dm k n ex ey em hn hm hk => by
  wp_start as ⟨Hs, Hc, Hx, Hy, Hm⟩
  ihave %wf := ownSlice_wf $$ Hs
  ihave %hx := ownSlice_len $$ Hx
  ihave %hy := ownSlice_len $$ Hy
  ihave %hmod := ownSlice_len $$ Hm
  ihave %hb := words_bound x dx xs $$ Hx
  unfold maxAddr at hb
  have lx := hx.1.trans (congrArg sint.nat ex)
  have ly := hy.1.trans (congrArg sint.nat ey)
  have lm := hmod.1.trans (congrArg sint.nat em)
  have hn' : 0 < sint.nat n := by word
  wp_auto
  simp only [ex, decide_true, Bool.not_true]
  wp_auto
  rw [ey, decide_eq_true rfl]
  wp_auto
  rw [em, decide_eq_true rfl]
  wp_auto
  wp_method_call
  wp_auto
  have hw : 0 ≤ sint.Z (n * W64 2) ∧ sint.Z (n * W64 2) + 4 < 2^63 := by word
  wp_apply wp_make_owned wp_make s ws (n*W64 2) hw.1 (.inr hw.2) s rfl rfl $$ [$Hs $Hc] as
    %z ⟨%zs, Hz, Hzc, Ho, Hoc, %hz⟩
  ihave Hb := backing.make s z ws (n*W64 2) (by intro h; rw [hz.1]; exact (hz.2 h).1)
    $$ [$Ho $Hoc]
  ihave %lz := ownSlice_len $$ Hz
  ihave %wz := ownSlice_wf $$ Hz
  have hlen : zs.length = sint.nat n + sint.nat n := by rw [lz.1, hz.1]; word
  wp_apply wp_slice_clear $$ Hz as Hz
  ihave HI : (∃ (j c : w64) (ps vs : List w64),
      "z" ∷ z_ptr ↦ z ∗ "n" ∷ n_ptr ↦ n ∗ "i" ∷ i_ptr ↦ j ∗ "c" ∷ c_ptr ↦ c ∗
      "Hz" ∷ z ↦* ((ps ++ vs) ++ List.replicate (sint.nat n - sint.nat j) (W64 0)) ∗
      "%state" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z n ∧ ps.length = sint.nat j ∧
        vs.length = sint.nat n ∧ MontgomeryState (sint.nat n) (sint.nat j) (natValue xs)
          (natValue (ys.take (sint.nat j))) (natValue ms) (natValue vs) c⌝ :
        IProp GF) $$ [z n i c Hz]
  · iexists (W64 0), (W64 0), [], List.replicate (sint.nat n) (W64 0)
    rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, List.nil_append,
      List.replicate_append_replicate, ← hlen, show zero_val w64 = W64 0 from rfl]
    iframe
    ipureintro
    refine ⟨by decide, by word, rfl, List.length_replicate, ?_⟩
    rw [List.take_zero, show natValue (List.replicate (sint.nat n) (W64 0)) = 0 from natValue_pad [] _]
    exact MontgomeryState.start _ _ _
  wp_for HI
  obtain ⟨hj, hj', lp, lv, st⟩ := state
  have ln : sint.Z z.len = 2 * sint.Z n := by rw [hz.1]; word
  by_cases h : sint.Z j < sint.Z n
  · rw [decide_eq_true h, ite_eq_left rfl]
    wp_auto
    have hi : sint.nat j < ys.length := by word
    obtain ⟨digit, hd⟩ : ∃ d, ys[sint.nat j]? = some d := ⟨_, List.getElem?_eq_getElem hi⟩
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z y.len by word)]
    wp_apply wp_load_slice_index y (sint.Z j) ys dy digit hj $$ [Hy] as Hy
    · iframe; ipureintro; exact hd
    let endPos := n + j
    have range : 0 ≤ sint.Z endPos ∧ sint.Z endPos < sint.Z z.len := by unfold endPos; word
    have len : (ps ++ vs).length = sint.nat endPos := by rw [List.length_append]; unfold endPos; word
    have bound : sint.Z j ≤ sint.Z endPos := by unfold endPos; word
    icases (ownSlice_split_all endPos z _ _ ⟨range.1, by omega⟩).1 $$ Hz with ⟨Hz, Htail⟩
    rw [← len, List.take_left, List.drop_left]
    icases (ownSlice_split j z _ (ps ++ vs) (W64 0) endPos ⟨by decide, by word, bound⟩).1 $$ Hz
      with ⟨Hlo, Hmid⟩
    rw [show sint.nat j - sint.nat (W64 0) = ps.length by word, List.take_left, List.drop_left]
    let mid := slice.slice z w64 j endPos
    have midlen : n = mid.len := by change n = n+j-j; word
    ihave %xne := words_ne mid x vs xs dx (by omega) (by omega) $$ [$Hmid $Hx]
    have addX := wp_addMul mid mid x vs vs xs (DFrac.own 1) dx digit (W64 0)
      rfl (ex.trans midlen) (fun _ => rfl) (fun h => absurd h xne)
    simp only [otherWords, ↓reduceIte, ite_eq_right xne] at addX
    have safe : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z (n+j) ∧ sint.Z (n+j) ≤ sint.Z z.cap := by word
    rw [ite_eq_left safe]
    wp_auto
    rw [ite_eq_left safe]
    wp_auto
    wp_apply addX $$ [Hmid Hx] as %c2 ⟨%us, Hmid, -, Hx, %hu⟩
    · iframe
    ihave %hlu := ownSlice_len $$ Hmid
    have lu : us.length = sint.nat n := hlu.1.trans (congrArg sint.nat midlen.symm)
    obtain _ | ⟨w, us⟩ := us
    · simp at lu; omega
    have lpw : (ps ++ w :: us).length = sint.nat endPos := by rw [List.length_append, lu]; rw [List.length_append] at len; omega
    ihave Hz := ownSlice_combine j z _ ps (w :: us) (W64 0) endPos
      ⟨by word, by decide, by word, bound⟩ $$ Hlo
    ihave Hz := Hz $$ Hmid
    ihave Hz := combine_words z endPos (ps ++ w :: us) _ lpw ⟨range.1, by omega⟩ $$ [$Hz $Htail]
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len by omega)]
    wp_apply wp_load_slice_index z (sint.Z j) _ _ w hj $$ [Hz] as Hz
    · iframe; ipureintro
      rw [List.append_assoc, show (sint.Z j).toNat = ps.length from lp.symm, List.getElem?_append_right (by omega), Nat.sub_self]
      rfl
    icases (ownSlice_split_all endPos z _ _ ⟨range.1, by omega⟩).1 $$ Hz with ⟨Hz, Htail⟩
    rw [← lpw, List.take_left, List.drop_left]
    icases (ownSlice_split j z _ (ps ++ w :: us) (W64 0) endPos ⟨by decide, by word, bound⟩).1 $$ Hz
      with ⟨Hlo, Hmid⟩
    rw [show sint.nat j - sint.nat (W64 0) = ps.length by word, List.take_left, List.drop_left]
    ihave %mne := words_ne mid m (w :: us) ms dm (by omega) (by omega) $$ [$Hmid $Hm]
    have addM := wp_addMul mid mid m (w :: us) (w :: us) ms (DFrac.own 1) dm (w*k) (W64 0)
      rfl (em.trans midlen) (fun _ => rfl) (fun h => absurd h mne)
    simp only [otherWords, ↓reduceIte, ite_eq_right mne] at addM
    rw [ite_eq_left safe]
    wp_auto
    rw [ite_eq_left safe]
    wp_auto
    wp_apply addM $$ [Hmid Hm] as %c3 ⟨%ts, Hmid, -, Hm, %ht⟩
    · iframe
    ihave %hlt := ownSlice_len $$ Hmid
    have lt : ts.length = sint.nat n := hlt.1.trans (congrArg sint.nat midlen.symm)
    have lpt : (ps ++ ts).length = sint.nat endPos := by rw [List.length_append, lt]; rw [List.length_append] at len; omega
    ihave Hz := ownSlice_combine j z _ ps ts (W64 0) endPos ⟨by word, by decide, by word, bound⟩ $$ Hlo
    ihave Hz := Hz $$ Hmid
    ihave Hz := combine_words z endPos (ps ++ ts) _ lpt ⟨range.1, by omega⟩ $$ [$Hz $Htail]
    rw [ite_eq_left range]
    wp_apply wp_store_slice_index z (sint.Z endPos) _ (c+c2+c3) $$ [Hz] as Hz
    · iframe; ipureintro
      rw [List.length_append, lpt, List.length_replicate]
      word
    have inc : sint.nat (j + W64 1) = sint.nat j + 1 := by word
    have hrem : sint.nat n - sint.nat j = (sint.nat n - (sint.nat j + 1)) + 1 := by omega
    rw [hrem, List.replicate_succ, List.set_append_right _ _ (Nat.le_of_eq lpt),
      lpt, Nat.sub_self, List.set_cons_zero]
    rw [lv, show uint.Z (W64 0) = 0 from rfl, Int.add_zero] at hu
    rw [lu, show uint.Z (W64 0) = 0 from rfl, Int.add_zero] at ht
    have cancel := mont_cancel _ k w c3 _ hn' us ts hk ht
    have st' := st.step hn' digit (w*k) c2 c3 _ (natValue (ts.drop 1)) hu
      (by rw [← cancel]; exact ht)
    rw [← natValue_take_step _ _ _ (hd)] at st'
    wp_auto
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ c_ptr ↦ montCarry c c2 c3)))
      $$ [c cy c3]
    · wp_if_destruct
      · simp only [montCarry, Hif, true_or, ↓reduceIte]
        iframe
      have first := Hif
      wp_if_destruct <;> simp only [montCarry, first, Hif, false_or, ↓reduceIte] <;> iframe
    iintro %ret ⟨%hr, c⟩
    subst ret
    wp_for_post
    iframe
    iexists (j+W64 1), (montCarry c c2 c3), (ps ++ ts.take 1), (ts.drop 1 ++ [c+c2+c3])
    rw [inc, List.append_assoc ps (ts.take 1), ← List.append_assoc (ts.take 1),
      List.take_append_drop]
    simp only [List.append_assoc, List.singleton_append]
    iframe
    ipureintro
    refine ⟨by word, by word, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_take]; omega
    · rw [List.length_append, List.length_drop]; simp; omega
    rw [natValue_snoc, List.length_drop, lt]
    exact st'
  rw [decide_eq_false h, ite_eq_right (by decide), ite_eq_right (by decide)]
  have eq : sint.nat j = sint.nat n := by word
  rw [eq] at lp st
  rw [eq, Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [← ly, List.take_length, ly] at st
  wp_auto
  let lo := slice.slice z w64 (W64 0) n
  let hi := slice.slice z w64 n z.len
  have le : sint.Z n ≤ sint.Z z.len := by omega
  have llo : lo.len = n := (slice_prefix_len z n).1
  have lhi : hi.len = n := by change z.len - n = n; word
  icases (ownSlice_split_all n z _ (ps ++ vs) ⟨by omega, le⟩).1 $$ Hz with ⟨Hlo, Hhi⟩
  rw [← lp, List.take_left, List.drop_left]
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ z ∗ n_ptr ↦ n ∗
    m ↦*{dm} ms ∗ hi ↦* vs ∗ ∃ rs : List w64, lo ↦* rs ∗
      ⌜natValue ms ∣ radix (sint.nat n)*natValue rs - natValue xs*natValue ys ∧
        (natValue xs < radix (sint.nat n) → 0 < natValue ms → natValue ys = 1 → natValue rs ≤ natValue ms)⌝)))
    $$ [z n m Hm Hlo Hhi]
  · wp_if_destruct
    all_goals
      rw [ite_eq_left (by word)]
      wp_auto
      rw [ite_eq_left (by word)]
      wp_auto
    · wp_apply wp_slice_copy lo ps hi vs (DFrac.own 1) $$ [$Hlo $Hhi] as %nr ⟨-, Hlo, Hhi⟩
      rw [show ps.length = vs.length by omega, List.take_length,
        List.drop_of_length_le (show ps.length ≤ vs.length by omega), List.append_nil]
      iframe
      ipureintro
      refine ⟨rfl, ?_⟩
      apply st.finish
      rw [show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.sub_zero]
    ihave %ne := words_ne lo hi ps vs _ (by omega) (by omega) $$ [$Hlo $Hhi]
    ihave %nme := words_ne lo m ps ms dm (by omega) (by omega) $$ [$Hlo $Hm]
    have sub := wp_sub lo hi m ps vs ms (DFrac.own 1) dm (lhi.trans llo.symm) (em.trans llo.symm)
      (fun h => absurd h ne) (fun h => absurd h nme)
    simp only [otherWords, ite_eq_right ne, ite_eq_right nme] at sub
    wp_apply sub $$ [$Hlo $Hhi $Hm] as %b ⟨%rs, Hlo, Hhi, Hm, %hb, %hs⟩
    rw [lp] at hs
    iframe
    ipureintro
    refine ⟨rfl, ?_⟩
    exact st.subtract Hif (natValue_nonneg xs) (by rw [← lx]; exact natValue_lt_radix _)
      (natValue_nonneg ys) (by rw [← ly]; exact natValue_lt_radix _) hm
      _ _ (natValue_nonneg _) hb hs
  iintro %ret ⟨%hr, z, n, Hm, Hhi, %rs, Hlo, %hres⟩
  subst ret
  wp_auto
  rw [ite_eq_left (by word)]
  wp_auto
  ihave Hcap := ownSlice_slice_absorb_capacity z _ (W64 0) n
    ⟨by decide, by word, le⟩ $$ [$Hhi $Hzc]
  ihave Hback : backing z lo $$ []
  · unfold backing; ileft; ipureintro; rw [llo]
  iapply HΦ
  iexists rs
  iframe Hlo Hcap Hx Hy Hm
  ihave Hb := backing.trans s z lo wf $$ [$Hb $Hback]
  iframe
  ipureintro
  rw [lp]
  exact ⟨llo, hres.1, hres.2 (by rw [← lx]; exact natValue_lt_radix _) hm⟩

end proof

end Perennial
