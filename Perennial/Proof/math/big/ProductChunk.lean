/-
Accumulating successive products in the unequal-length branch of nat.mul.
-/
module

public import Perennial.Proof.math.big.FixedProduct
public import Perennial.Proof.math.big.Karatsuba

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- At the last iteration the source chunk can be shorter than the multiplier. -/
theorem product_chunk (xs ys : List w64) (i : Nat) (hi : i ≤ xs.length) :
    natValue (xs.take i) * natValue ys +
      radix i * (natValue ((xs.drop i).take ys.length) * natValue ys) =
    natValue (xs.take (i + ys.length)) * natValue ys := by
  have h := natValue_append ((xs.take (i + ys.length)).take i) ((xs.take (i + ys.length)).drop i)
  rw [List.take_append_drop, List.take_take, Nat.min_eq_left (by omega), List.length_take,
    Nat.min_eq_left hi, ← List.take_drop] at h
  rw [h, Int.add_mul, Int.mul_assoc]

theorem product_prefix_fits (xs ys : List w64) (i : Nat) :
    natValue (xs.take i) * natValue ys < radix (xs.length + ys.length) := by
  have h := natValue_append (xs.take i) (xs.drop i)
  rw [List.take_append_drop] at h
  have hp := Int.mul_nonneg (show 0 ≤ radix (xs.take i).length from Int.pow_nonneg (by decide))
    (natValue_nonneg (xs.drop i))
  exact Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_right (by omega) (natValue_nonneg ys)) (product_fits xs ys)

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- The scratch buffer is reused each iteration. Only the normalized prefix
returned by mul contributes to the sum, even if old high words remain. -/
theorem wp_add_product_chunk (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (z t r : GoSlice) (xs ys zs ts rs : List w64) (i : w64)
    (hi : 0 ≤ sint.Z i ∧ sint.nat i ≤ xs.length)
    (hz : zs.length = xs.length + ys.length)
    (he : natValue zs = natValue (xs.take (sint.nat i)) * natValue ys)
    (hr : FixedResult (GF := GF) (hG := hG) t r ts rs
      (natValue ((xs.drop (sint.nat i)).take ys.length) * natValue ys)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ t ↦* rs }}
      (App (App (Val (@! addTo)) (Val #(slice.slice z w64 i z.len))) (Val #r))
    {{ RET #(); ∃ out : List w64, z ↦* out ∗ t ↦* rs ∗
      ⌜natValue out = natValue (xs.take (sint.nat i + ys.length)) * natValue ys⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Ht⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  have split := ownSlice_split_all (GF := GF) r.len t (DFrac.own 1) rs hr.bounds
  rw [← hr.prefix_eq] at split
  icases split.1 $$ Ht with ⟨Hr, Htail⟩
  have h := product_chunk xs ys _ hi.2
  rw [← he, ← hr.result] at h
  wp_apply wp_addTo_shifted wp_addTo z r zs _ i _ (by word) (.inl hr.normal)
    (by rw [h, hz]; exact product_prefix_fits _ _ _) $$ [$Hz $Hr] as ⟨%out, Hz, Hr, %ho⟩
  ihave Ht := split.2 $$ [$Hr $Htail]
  iapply HΦ
  iexists out
  iframe
  ipureintro
  exact ho.trans h

end Perennial.math.big
