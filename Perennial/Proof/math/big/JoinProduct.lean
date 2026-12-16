/- Recombining the three recursive products of Karatsuba. -/
module

public import Perennial.Proof.math.big.MiddleSum
public import Perennial.Proof.math.big.Karatsuba

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem cross_nonneg (x y : List w64) (k : Nat) (lo hi : Int)
    (hl : lo = natValue (x.take k) * natValue (y.take k))
    (hh : hi = natValue (x.drop k) * natValue (y.drop k)) :
    0 ≤ (natValue (x.take k) - natValue (x.drop k)) *
      (natValue (y.drop k) - natValue (y.take k)) + lo + hi := by
  have a := Int.mul_nonneg (natValue_nonneg (x.take k)) (natValue_nonneg (y.drop k))
  have b := Int.mul_nonneg (natValue_nonneg (x.drop k)) (natValue_nonneg (y.take k))
  rw [hl, hh]
  grind

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- Open the middle header for the final read of its magnitude. -/
theorem middle.read (t : GoSlice) (u : Loc) (m : Int) (hm : 0 ≤ m) :
    middle (GF := GF) t u m ⊢ ∃ (r : GoSlice) (rs : List w64) (sr : Bool),
      u ↦ Int'.mk sr r ∗ r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing t r ∗
      ⌜natNormalized rs ∧ natValue rs = m⌝ := by
  unfold middle
  iintro ⟨%r, %rs, %sr, Hu, Hr, Hc, Hback, %hn, %he⟩
  iexists r, rs, sr
  iframe
  ipureintro
  have := natValue_nonneg rs
  split at he <;> exact ⟨hn, by omega⟩

/-- Add the cross term at the half-width offset. Since the entire
product fits in the output array, addTo cannot discard a carry. -/
theorem wp_join_product (wp_addTo : addTo.spec (GF := GF) (hG := hG))
    (z t r : GoSlice) (xs ys lo hi rs : List w64) (k : w64)
    (ht : 0 ≤ sint.Z t.len ∧ sint.Z t.len ≤ sint.Z t.cap)
    (hk : 0 ≤ sint.Z k ∧ sint.nat k ≤ xs.length ∧ sint.nat k ≤ ys.length)
    (ll : lo.length = 2 * sint.nat k) (lh : lo.length + hi.length = xs.length + ys.length)
    (hl : natValue lo = natValue (xs.take (sint.nat k)) * natValue (ys.take (sint.nat k)))
    (hh : natValue hi = natValue (xs.drop (sint.nat k)) * natValue (ys.drop (sint.nat k)))
    (hn : natNormalized rs)
    (hm : natValue rs = (natValue (xs.take (sint.nat k)) - natValue (xs.drop (sint.nat k))) *
      (natValue (ys.drop (sint.nat k)) - natValue (ys.take (sint.nat k))) + natValue lo + natValue hi) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* (lo ++ hi) ∗
       r ↦* rs ∗ ownSliceCap w64 r (DFrac.own 1) ∗ backing t r }}
      (App (App (Val (@! addTo)) (Val #(slice.slice z w64 k z.len))) (Val #r))
    {{ RET #(); ∃ out buf : List w64, z ↦* out ∗ t ↦* buf ∗
      ⌜natValue out = natValue xs * natValue ys⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hr, Hc, Hback⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  rw [List.length_append] at lz
  have hsum := karatsuba_join xs ys _ hk.2.1 hk.2.2 _ _ _ hl hh hm
  have hfit : natValue (lo ++ hi) + radix (sint.nat k) * natValue rs < radix (lo ++ hi).length := by
    rw [natValue_append, List.length_append, lh, ll, hsum]
    exact product_fits xs ys
  wp_apply wp_addTo_shifted wp_addTo z r (lo ++ hi) rs k _ (by word) (.inl hn) hfit
    $$ [$Hz $Hr] as ⟨%out, Hz, Hr, %ho⟩
  icases backing.recover t r rs ht $$ [$Hback $Hr $Hc] with ⟨%buf, Ht, -⟩
  iapply HΦ
  iexists out, buf
  iframe
  ipureintro
  rw [ho, natValue_append, ll, hsum]

end Perennial.math.big
