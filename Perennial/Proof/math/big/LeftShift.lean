/-
The source of a left shift can overlap the destination at a lower address.
-/
module

public import Perennial.Proof.math.big.ShiftWords
public import Perennial.Proof.math.big.BitUpdate
public import Perennial.Spec.math.big.lshVU

@[expose] public section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem shifted_value (rs xs : List w64) (c u : w64) (k : Nat)
    (hk : k = (u / W64 64).toNat)
    (hv : natValue rs + radix rs.length * uint.Z c = natValue xs * 2 ^ (u % W64 64).toNat) :
    natValue (List.replicate k (W64 0) ++ (rs ++ [c])) = natValue xs * 2 ^ u.toNat := by
  have hz : natValue (List.replicate k (W64 0)) = 0 := natValue_pad [] k
  rw [natValue_append, List.length_replicate, hz, natValue_snoc, hv, shift_parts u,
    Int.pow_add, Int.pow_mul, hk]
  unfold radix
  grind

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

omit [GooseSemantics] in
theorem shift_source_left (z x : GoSlice) (zs xs : List w64) (k n : w64)
    (hk : 0 ≤ sint.Z k) (hl : xs.length ≤ sint.nat n)
    (hp : x.ptr = z.ptr) (hv : xs = zs.take xs.length) :
    shiftSource (fun i j => j ≤ i) (slice.slice z w64 k n) x (slice.slice z w64 (W64 0) k)
      (subslice (sint.nat k) (sint.nat n) zs) xs (zs.take (sint.nat k)) := by
  intro i w h
  have hi : i < xs.length := by
    apply Nat.lt_of_not_le; intro h'
    rw [List.getElem?_eq_none (by omega)] at h
    contradiction
  rw [hv, List.getElem?_take, ite_eq_left hi] at h
  by_cases hlt : i < sint.nat k
  · right
    refine ⟨i, by rw [List.getElem?_take, ite_eq_left hlt, h], ?_⟩
    simp only [sliceIndexRef, slice.slice, show sint.Z (W64 0) = 0 from rfl,
      go.arrayIndexRef_0, hp]
  left
  refine ⟨i - sint.nat k, by omega, ?_, ?_⟩
  · rw [subslice, List.getElem?_drop, Nat.add_sub_of_le (by omega), List.getElem?_take,
      ite_eq_left (by omega), h]
  simp only [sliceIndexRef, slice.slice, ← go.arrayIndexRef_add, hp]
  congr 1
  unfold sint.nat sint.Z at *
  omega

theorem join_window (z : GoSlice) (k n : w64) (lo mid hi : List w64)
    (hb : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z n ∧ sint.Z n ≤ sint.Z z.len)
    (hl : lo.length = sint.nat k) (hm : lo.length + mid.length = sint.nat n) :
    (slice.slice z w64 (W64 0) k ↦* lo ∗ slice.slice z w64 k n ↦* mid ∗
      slice.slice z w64 n z.len ↦* hi : IProp GF) ⊢ z ↦* (lo ++ mid ++ hi) := by
  iintro ⟨Hl, Hm, Hh⟩
  ihave H := ownSlice_combine k z _ lo mid (W64 0) n
    ⟨by rw [hl]; word, by decide, by word, hb.2.1⟩ $$ Hl
  ihave H := H $$ Hm
  iapply combine_words _ _ _ _ (by rw [List.length_append, hm]) ⟨by omega, hb.2.2⟩
  iframe

theorem wp_shift_copy {st t : go.GoType} [st ↓u go.SliceType t] [IntoValTyped (GF := GF) w64 t]
    (z x : GoSlice) (zs xs : List w64) (d : Option DFrac) (k n : w64)
    (hb : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z n ∧ sint.Z n ≤ sint.Z z.len)
    (hl : sint.nat k + xs.length = sint.nat n) (hx : xs.length = sint.nat x.len) (hpos : 0 ≤ sint.Z x.len)
    (ha : d = none → x = slice.slice z w64 (W64 0) x.len ∧ xs = zs.take xs.length) :
    {{ (z ↦* zs ∗ operand d x xs : IProp GF) }}
      (App (App (Val #(functions go.copy [st])) (Val #(slice.slice z w64 k n))) (Val #x))
    {{ (m : w64), RET #m;
      z ↦* (zs.take (sint.nat k) ++ xs ++ zs.drop (sint.nat n)) ∗ operand d x xs }} := by
  iintro %Φ ⟨Hz, Hx⟩ HΦ
  ihave %hz := ownSlice_len $$ Hz
  have lz : sint.nat n ≤ zs.length := by rw [hz.1]; word
  have lp : (zs.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have lm : (subslice (sint.nat k) (sint.nat n) zs).length = xs.length := by
    rw [subslice, List.length_drop, List.length_take, Nat.min_eq_left lz]; omega
  cases d with
  | some dq =>
    simp only [operand]
    icases (ownSlice_slice k n z _ zs hb).1 $$ Hz with ⟨Hp, Hm, Ht⟩
    wp_apply wp_slice_copy $$ [$Hm $Hx] as %m ⟨-, Hm, Hx⟩
    rw [lm, List.take_length, List.drop_eq_nil_of_le (Nat.le_of_eq lm), List.append_nil]
    iapply HΦ
    iframe Hx
    iapply join_window z k n _ _ _ hb lp (by omega)
    iframe
  | none =>
    obtain ⟨he, hv⟩ := ha rfl
    have h := wp_slice_copy_within (s := .NotStuck) (E := ⊤) (st := st) (t := t) (GF := GF)
      z zs k n (W64 0) x.len hb ⟨by decide, by word, by word⟩
    rw [← he] at h
    wp_apply h $$ Hz as %m ⟨-, Hz⟩
    rw [show sint.nat n - sint.nat k = xs.length by omega,
      show sint.nat x.len - 0 = xs.length by word,
      List.drop_eq_nil_of_le (Nat.le_of_eq lm), List.append_nil,
      show subslice 0 (sint.nat x.len) zs = xs by
        rw [← hx, subslice, List.drop_zero]; exact hv.symm, List.take_length]
    iapply HΦ
    iframe

theorem wp_shift_left (wp_lshVU : lshVU.spec (GF := GF) (hG := hG))
    (z x : GoSlice) (zs xs : List w64) (d : Option DFrac) (k n v : w64)
    (hb : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z n ∧ sint.Z n ≤ sint.Z z.len)
    (hl : sint.nat k + xs.length = sint.nat n) (hx : x.len = n - k)
    (hp : 0 < xs.length) (hs : 0 < v.toNat ∧ v.toNat < 64)
    (ha : d = none → x.ptr = z.ptr ∧ xs = zs.take xs.length) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ operand d x xs }}
      (App (App (App (Val (@! lshVU)) (Val #(slice.slice z w64 k n))) (Val #x)) (Val #v))
    {{ (c : w64), RET #c; ∃ rs : List w64,
      z ↦* (zs.take (sint.nat k) ++ rs ++ zs.drop (sint.nat n)) ∗ operand d x xs ∗
      ⌜rs.length = xs.length ∧ natValue rs + radix rs.length * uint.Z c = natValue xs * 2 ^ v.toNat⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hx⟩ HΦ
  ihave %hz := ownSlice_len $$ Hz
  have lz : sint.nat n ≤ zs.length := by rw [hz.1]; word
  have lp : (zs.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have lm : (subslice (sint.nat k) (sint.nat n) zs).length = xs.length := by
    rw [subslice, List.length_drop, List.length_take, Nat.min_eq_left lz]; omega
  icases (ownSlice_slice k n z _ zs hb).1 $$ Hz with ⟨Hp, Hm, Ht⟩
  cases d
  focus
    have h := shift_source_left (GF := GF) z x zs xs k n hb.1 (by omega) (ha rfl).1 (ha rfl).2
    wp_apply wp_lshVU _ _ _ _ _ _ _ v hx lm.symm hp hs h $$ [$Hm $Hp]
      as %c ⟨%rs, Hr, Hp, %hv⟩
  rotate_left
  focus
    simp only [operand]
    wp_apply wp_lshVU (slice.slice z w64 k n) x x _ xs xs _ v hx lm.symm hp hs
      (fun i w h => .inr ⟨i, h, rfl⟩) $$ [$Hm $Hx] as %c ⟨%rs, Hr, Hx, %hv⟩
  all_goals
    ihave %lr := ownSlice_len $$ Hr
    have he : rs.length = xs.length := by rw [lr.1]; change sint.nat (n - k) = _; word
    iapply HΦ
    iexists rs
    iframe Hx
    isplitl
    · iapply join_window z k n _ _ _ hb lp (by omega)
      iframe
    ipureintro
    rw [he]
    exact ⟨rfl, by rw [lm] at hv; exact hv⟩

end Perennial.math.big
