/-
Recursive division below divRecursiveThreshold. The recursive step normalizes
its input window and leaves the discarded zero words in the backing array.
-/
module

public import Perennial.Proof.math.big.RecursiveDivision
public import Perennial.Proof.math.big.Operand

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem norm_length (vs : List w64) (n : Nat) (hv : natNormalized vs)
    (hl : n ≤ vs.length) (he : natValue (vs.take n) = natValue vs) : n = vs.length := by
  by_cases h : n < vs.length
  · have := natValue_lt_of_length_lt (vs.take n) vs hv (by rw [List.length_take]; omega)
    omega
  omega

theorem zero_suffix (us : List w64) (n : Nat) (he : natValue (us.take n) = natValue us) :
    natValue (us.drop n) = 0 := by
  have hs := natValue_append (us.take n) (us.drop n)
  rw [List.take_append_drop, he] at hs
  have hp := radix_pos (us.take n).length
  have := natValue_nonneg (us.drop n)
  by_cases h : 0 < natValue (us.drop n)
  · have := Int.mul_pos hp h; omega
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
/-- After normalization the recursive call can change any word of the
retained prefix. Keep the discarded suffix in the caller's frame. -/
theorem divisionFrame.prefix {s q u v : GoSlice} {F : IProp GF} {vs : List w64} {dq : DFrac}
    (hc : divisionFrame s F q u v vs dq) (a : GoSlice) (hi : List w64)
    (ae : a = slice.slice u w64 (W64 0) a.len) (hb : 0 ≤ sint.Z a.len ∧ sint.Z a.len ≤ sint.Z u.len) :
    divisionFrame s (iprop(F ∗ slice.slice u w64 a.len u.len ↦* hi)) q a v vs dq := by
  intro qs lo
  have h := hc qs (lo ++ hi)
  unfold covers at *
  iintro ⟨⟨HF, Hhi⟩, Hq, Ha, Hv⟩
  ihave %ll := ownSlice_len $$ Ha
  have cut := ownSlice_split_all (GF := GF) a.len u (DFrac.own 1) (lo ++ hi) hb
  rw [← ae, List.take_left' ll.1, List.drop_left' ll.1] at cut
  ihave Hu := cut.2 $$ [$Ha $Hhi]
  icases h $$ [$HF $Hq $Hu $Hv] with ⟨%ws, Hs, Hback⟩
  iexists ws; iframe Hs
  iintro Hs
  icases Hback $$ Hs with ⟨HF, Hq, Hu, Hv⟩
  icases cut.1 $$ Hu with ⟨Ha, Hhi⟩
  iframe

variable [package_sem : math.big.Assumptions]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem wp_divRecursiveStep_small
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (wp_divBasic : nat.divBasic.spec (GF := GF) (hG := hG)) :
    divisionStep (GF := GF) (hG := hG) 39 :=
    fun p s F q u v qs us vs dq depth hn hv _ hz hfit hc => by
  have hfit := hfit.fits hv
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
  rw [decide_eq_true (show sint.Z v.len < sint.Z (W64 40) by word)]
  wp_auto
  wp_method_call
  wp_auto
  let k := sint.nat a.len
  let lo := us.take k
  let hi := us.drop k
  have ll : lo.length = k := by
    unfold lo k; rw [List.length_take, Nat.min_eq_left (by word)]
  have hs : natValue lo < radix (qs.length + vs.length) := by
    rw [radix_add]
    exact Int.lt_trans (av ▸ hfit : natValue lo < radix qs.length * natValue vs)
      (Int.mul_lt_mul_of_pos_left (natValue_lt_radix vs) (radix_pos _))
  have hlen : lo.length - vs.length ≤ qs.length := by
    have := normalized_fits lo _ an hs
    omega
  have hz' : natValue (qs.drop (lo.length + 1 - vs.length)) = 0 := by
    apply zero_suffix
    have h := natValue_append (qs.take (lo.length + 1 - vs.length)) (qs.drop (lo.length + 1 - vs.length))
    rw [List.take_append_drop] at h
    have := natValue_nonneg (qs.take (lo.length + 1 - vs.length))
    have := Int.mul_nonneg (Int.le_of_lt (radix_pos (qs.take (lo.length + 1 - vs.length)).length))
      (natValue_nonneg (qs.drop (lo.length + 1 - vs.length)))
    omega
  let G := iprop(F ∗ slice.slice u w64 a.len u.len ↦* hi)
  have hc' := hc.prefix a hi ae ⟨a0, al⟩ qs lo
  icases (ownSlice_split_all a.len u _ us ⟨a0, al⟩).1 $$ Hu with ⟨Ha, Hhi⟩
  rw [← ae]
  ihave HG : G $$ [HF Hhi]
  · unfold G; iframe
  wp_apply wp_divBasic p s G q a v qs lo vs dq hv hlen (by unfold lo k; rw [av]; exact hfit) hz' hc'
    $$ [$Hp $HG $Hq $Ha $Hv] as ⟨%out, %rem, Hp, ⟨HF, Hhi⟩, Hq, Ha, Hv, %hdiv⟩
  ihave %lr := ownSlice_len $$ Ha
  have hjoin := combine_words (GF := GF) u a.len rem hi lr.1 ⟨a0, al⟩
  rw [← ae] at hjoin
  ihave Hu := hjoin $$ [$Ha $Hhi]
  iapply HΦ
  iexists out, rem ++ hi
  iframe
  ipureintro
  have hzero := zero_suffix us _ av
  rw [natValue_append, show natValue hi = 0 from hzero, Int.mul_zero, Int.add_zero, ← av]
  exact hdiv

end Perennial.math.big
