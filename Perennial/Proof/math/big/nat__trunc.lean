/-
The proof of `math/big.nat.trunc`.
-/
module

public import Perennial.Spec.math.big.nat__trunc
public import Perennial.Spec.math.big.nat__set
public import Perennial.Proof.math.big.Make
public import Perennial.Proof.math.big.Normalize
public import Perennial.Proof.math.big.Truncation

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

theorem math.big.nat.trunc.wp_proof
    (wp_set : math.big.nat.set.spec (GF := GF) (hG := hG))
    (wp_make : math.big.nat.make.spec (GF := GF) (hG := hG))
    (wp_norm : math.big.nat.norm.spec (GF := GF) (hG := hG)) :
    math.big.nat.trunc.spec (GF := GF) (hG := hG) := fun s x ws xs d u ha nx hu => by
  wp_start as ⟨Hs, Hc, Hx⟩
  ihave %hx := operand_info s x ws xs d ha $$ [$Hs $Hx]
  ihave %hs := ownSlice_wf $$ Hs
  unfold maxAddr at hx
  wp_auto
  let n := (u + W64 64 - W64 1) / W64 64
  have hn : 0 ≤ sint.Z n := by unfold n; word
  have hc : sint.nat n = (u.toNat + 63)/64 := by unfold n; word
  wp_if_destruct
  · wp_method_call
    wp_auto
    wp_apply wp_set s ws x xs d ha s rfl rfl $$ [$Hs $Hc $Hx] as %r ⟨Hr, Hrc, Hb, Hx⟩
    have h : xs.length < sint.nat n := by unfold n; word
    have hb := natValue_lt_radix xs
    unfold radix at hb
    rw [← Int.pow_mul] at hb
    have hl : (2 : _root_.Int)^(64*xs.length) ≤ 2^u.toNat := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (show 64*xs.length ≤ u.toNat by omega)
    iapply HΦ
    iexists xs
    iframe
    ipureintro; exact ⟨nx (by omega), (Int.emod_eq_of_lt (natValue_nonneg _) (by omega)).symm⟩
  have hle : sint.nat n ≤ xs.length := by unfold n; word
  have hl : sint.Z n ≤ sint.Z x.len := by word
  wp_method_call
  wp_auto
  wp_apply wp_make s n hn (.inr (by omega)) as %z Hz
  wp_bind (App (App (Val #(functions go.copy [nat.ty])) _) _)
  iapply (wp_wand (Φ := fun ret => iprop(∃ a : w64, ⌜ret = #a⌝ ∗ z ↦* (xs.take (sint.nat n)) ∗
    ownSliceCap w64 z (DFrac.own 1) ∗ backing s z ∗ operand d x xs ∗ ⌜z.len = n⌝)))
    $$ [Hs Hc Hx Hz]
  · cases d with
    | none =>
      obtain ⟨rfl, rfl⟩ := ha rfl
      have hcap : sint.Z n ≤ sint.Z x.cap := by omega
      simp only [ite_eq_left hcap]
      icases Hz with %hz
      subst z
      have cp := wp_slice_copy_within (s := .NotStuck) (E := ⊤) (st := nat.ty) (t := Word.ty)
        (GF := GF) x xs (W64 0) n (W64 0) x.len
        ⟨by decide, by word, hl⟩ ⟨by decide, by word, by omega⟩
      rw [← slice_slice_trivial (V := w64)] at cp
      wp_apply cp $$ Hs as %nr ⟨-, Hs⟩
      iexists nr
      isplitr
      · ipureintro; rfl
      have len : sint.nat x.len = xs.length := by word
      simp only [subslice, len, Nat.sub_zero, List.take_zero, List.drop_zero, List.take_length,
        List.nil_append, List.drop_eq_nil_of_le (show (xs.take (sint.nat n)).length ≤ xs.length by rw [List.length_take]; omega),
        List.append_nil, List.take_append_drop]
      icases ownSlice_slice_with_cap (W64 0) n x xs ⟨by decide, by word, hl⟩
        $$ [$Hs $Hc] with ⟨-, Hr, Hrc⟩
      simp only [subslice, show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
      iframe Hr Hrc Hx
      isplitr
      · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
      ipureintro; exact (slice_prefix_len _ _).1
    | some dq =>
      simp only [operand]
      ihave H : (∃ vs : List w64, z ↦* vs ∗ ownSliceCap w64 z (DFrac.own 1) ∗
          backing s z ∗ ⌜z.len = n⌝ : IProp GF) $$ [Hs Hc Hz]
      · by_cases hb : sint.Z n ≤ sint.Z s.cap
        · simp only [ite_eq_left hb]
          icases Hz with %hz
          subst z
          icases bytes.ownSlice_reslice s ws n ⟨hn, hb⟩ $$ [$Hs $Hc] with ⟨%vs, Hz, Hc, -⟩
          iexists vs
          iframe
          isplitr
          · unfold backing; ileft; ipureintro; rw [(slice_prefix_len _ _).1]
          ipureintro; exact (slice_prefix_len _ _).1
        simp only [ite_eq_right hb]
        icases Hz with ⟨%vs, Hz, Hzc, %hz⟩
        iexists vs
        iframe Hz Hzc
        isplitl
        · unfold backing; iright; iexists ws; iframe
        ipureintro; exact hz
      icases H with ⟨%vs, Hz, Hc, Hb, %hz⟩
      ihave %hv := ownSlice_len $$ Hz
      wp_apply wp_slice_copy $$ [$Hz $Hx] as %nr ⟨-, Hz, Hx⟩
      have len : vs.length = sint.nat n := by rw [hv.1, hz]
      rw [len, List.drop_of_length_le (show vs.length ≤ xs.length by omega), List.append_nil]
      iframe
      ipureintro; exact ⟨nr, rfl, hz⟩
  iintro %ret ⟨%nr, %hr, Hz, Hc, Hb, Hx, %hz⟩
  subst ret
  wp_auto
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun ret => iprop(⌜ret = executeVal⌝ ∗ z_ptr ↦ z ∗
    ∃ zs : List w64, z ↦* zs ∗ ⌜natValue zs = natValue xs % 2^u.toNat⌝))) $$ [z n Hz]
  · wp_if_destruct
    · iframe z
      iexists xs.take (sint.nat n)
      iframe
      ipureintro
      have e : u.toNat = 64 * sint.nat n := by word
      rw [take_mod xs _ hle, e, Int.pow_mul]
      rfl
    let k := sint.nat n - 1
    have hk : k + 1 = sint.nat n := by unfold k; word
    have lt : k < xs.length := by omega
    have hi : 0 ≤ sint.Z (z.len - W64 1) ∧ sint.Z (z.len - W64 1) < sint.Z z.len := by word
    have he : (sint.Z (z.len - W64 1)).toNat = k := by word
    rw [ite_eq_left hi]
    wp_auto
    rw [ite_eq_left hi]
    wp_apply wp_load_slice_index z (sint.Z (z.len - W64 1)) _ _ xs[k] hi.1 $$ [Hz] as Hz
    · iframe; ipureintro
      rw [he, List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem lt]
    wp_auto
    wp_apply wp_store_slice_index z (sint.Z (z.len - W64 1)) _ _ $$ [Hz] as Hz
    · iframe; ipureintro; simp only [List.length_take]; word
    iframe z
    isplitr
    · ipureintro; rfl
    iexists _
    iframe
    ipureintro
    rw [he, ← hk]
    have hu' : u.toNat = 64*k + (u % W64 64).toNat := by word
    rw [hu']
    exact mask_mod xs k _ lt (by word)
  iintro %ret ⟨%hr, z, %zs, Hz, %hv⟩
  subst ret
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_norm_owned wp_norm z zs $$ [$Hz $Hc] as %r ⟨%rs, Hr, Hrc, %hr⟩
  ihave Hbr : backing z r $$ []
  · unfold backing; ileft; ipureintro; exact hr.1
  ihave Hb := backing.trans s z r hs $$ [$Hb $Hbr]
  iapply HΦ
  iexists rs
  iframe
  ipureintro; exact ⟨hr.2.2.1, hr.2.2.2.trans hv⟩

end proof

end Perennial
