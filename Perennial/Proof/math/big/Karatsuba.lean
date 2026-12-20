/-
Bounds and recombination for recursive magnitude multiplication.
-/
module

public import Perennial.Proof.math.big.Square
public import Perennial.Spec.math.big.addTo

@[expose] public section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem product_fits (xs ys : List w64) :
    natValue xs * natValue ys < radix (xs.length + ys.length) := by
  have hx := natValue_lt_radix xs
  have hy := natValue_lt_radix ys
  have := natValue_nonneg xs
  rw [show radix (xs.length + ys.length) = radix xs.length * radix ys.length from Int.pow_add _ _ _]
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hx) (natValue_nonneg ys))
    (Int.mul_lt_mul_of_pos_left hy (by omega))

theorem normalized_fits (xs : List w64) (n : Nat) (hn : natNormalized xs)
    (hb : natValue xs < radix n) : xs.length ≤ n := by
  induction n generalizing xs with
  | zero =>
    apply Classical.byContradiction
    intro h
    have := natValue_pos xs (by intro he; simp [he] at h) hn
    rw [show radix 0 = 1 from rfl] at hb
    omega
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [natValue, radix_succ] at hb
      have := show 0 ≤ uint.Z x by word
      exact Nat.succ_le_succ (ih xs (by
        cases xs <;> simp_all [natNormalized]) (by omega))

theorem karatsuba_join (x y : List w64) (k : Nat) (hx : k ≤ x.length) (hy : k ≤ y.length)
    (lo hi mid : Int)
    (hl : lo = natValue (x.take k) * natValue (y.take k))
    (hh : hi = natValue (x.drop k) * natValue (y.drop k))
    (hm : mid = (natValue (x.take k) - natValue (x.drop k)) *
      (natValue (y.drop k) - natValue (y.take k)) + lo + hi) :
    lo + radix (2*k) * hi + radix k * mid = natValue x * natValue y := by
  have split (ws : List w64) (h : k ≤ ws.length) :
      natValue ws = natValue (ws.take k) + radix k * natValue (ws.drop k) := by
    have e := natValue_append (ws.take k) (ws.drop k)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left h] at e
    exact e
  rw [radix_twice, split x hx, split y hy, hm, hl, hh]
  grind

theorem shifted_fits (lo hi xs : List w64)
    (hb : natValue (lo ++ hi) + radix lo.length * natValue xs < radix (lo ++ hi).length) :
    natValue hi + natValue xs < radix hi.length := by
  rw [natValue_append, List.length_append, show radix (lo.length + hi.length) =
    radix lo.length * radix hi.length from Int.pow_add _ _ _] at hb
  apply Classical.byContradiction
  intro h
  have := natValue_nonneg lo
  have hp := natValue_lt_radix lo
  have hm := Int.mul_le_mul_of_nonneg_left (show radix hi.length ≤ natValue hi + natValue xs by omega)
    (show 0 ≤ radix lo.length by omega)
  rw [Int.mul_add] at hm
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A bound on the result rules out a discarded carry and implies that
a normalized addend fits. An unnormalized addend needs a length bound. -/
theorem wp_addTo_shifted (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (z x : GoSlice) (zs xs : List w64) (k : w64) (dq : DFrac)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len)
    (hn : natNormalized xs ∨ xs.length ≤ zs.length - sint.nat k)
    (hb : natValue zs + radix (sint.nat k) * natValue xs < radix zs.length) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ x ↦*{dq} xs }}
      (App (App (Val (@! addTo)) (Val #(slice.slice z w64 k z.len))) (Val #x))
    {{ RET #(); ∃ rs : List w64, z ↦* rs ∗ x ↦*{dq} xs ∗
      ⌜natValue rs = natValue zs + radix (sint.nat k) * natValue xs⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hx⟩ HΦ
  ihave %hz := ownSlice_len $$ Hz
  have hl : (zs.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left (by rw [hz.1]; word)]
  have hf := shifted_fits (zs.take (sint.nat k)) (zs.drop (sint.nat k)) xs (by
    rw [List.take_append_drop, hl]; exact hb)
  have hlen : xs.length ≤ (zs.drop (sint.nat k)).length := by
    rcases hn with hn | hn
    · apply normalized_fits xs _ hn
      have := natValue_nonneg (zs.drop (sint.nat k)); omega
    rw [List.length_drop]; exact hn
  icases (ownSlice_split_all k z _ zs hk).1 $$ Hz with ⟨Hl, Hh⟩
  ihave %lh := ownSlice_len $$ Hh
  wp_apply wp_addTo _ x _ xs dq hlen $$ [$Hh $Hx] as ⟨%out, Hh, Hx, %he⟩
  ihave %lr := ownSlice_len $$ Hh
  obtain ⟨c, hc⟩ := he
  have hv := no_carry out c _ (by rw [lr.1, ← lh.1]; exact hf) hc
  ihave Hz := combine_words z k _ _ hl hk $$ [$Hl $Hh]
  iapply HΦ
  iexists _
  iframe
  ipureintro
  have he := natValue_append (zs.take (sint.nat k)) (zs.drop (sint.nat k))
  rw [List.take_append_drop, hl] at he
  rw [natValue_append, hl, hv, Int.mul_add, ← Int.add_assoc, ← he]

end Perennial.math.big
