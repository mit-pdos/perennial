/-
Recursive division subtracts a product in two stages. The low-word
subtraction leaves a borrow to be propagated through the high words.
-/
module

public import Perennial.Proof.math.big.TrialSubtract
public import Perennial.Proof.math.big.WideDivision
public import Perennial.Spec.math.big.subVW

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

/-- The current buffer exceeds the exact result by the pending borrow. -/
def pendingBorrow (zs : List w64) (k : Nat) (c : w64) (result : Int) : Prop :=
  0 ≤ result ∧ natValue zs - radix k * uint.Z c = result

namespace pendingBorrow
variable {zs : List w64} {k : Nat} {c : w64} {result : Int}
    (hb : pendingBorrow zs k c result)
include hb

theorem finish (hc : c = W64 0) : natValue zs = result := by
  have h := hb.2
  rw [hc, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.sub_zero] at h
  exact h

theorem available (hk : k ≤ zs.length) : uint.Z c ≤ natValue (zs.drop k) := by
  have h := hb.2
  have := hb.1
  rw [split_value zs k hk] at h
  have hl := natValue_lt_radix (zs.take k)
  rw [List.length_take, Nat.min_eq_left hk] at hl
  apply Classical.byContradiction
  intro he
  have hm := Int.mul_le_mul_of_nonneg_left (show natValue (zs.drop k) + 1 ≤ uint.Z c by omega)
    (Int.le_of_lt (radix_pos k))
  rw [Int.mul_add, Int.mul_one] at hm
  omega

theorem full (hk : k = zs.length) : c = W64 0 ∧ natValue zs = result :=
  no_borrow zs c result hb.1 (by rw [← hk]; exact hb.2)

end pendingBorrow

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

theorem wp_sub_prefix (wp_vec : subVV.spec (GF := GF) (hG := hG))
    (z y : GoSlice) (zs ys : List w64) (dq : DFrac) (k : w64)
    (hk : y.len = k) (hl : ys.length ≤ zs.length) (hv : natValue ys ≤ natValue zs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs ∗ y ↦*{dq} ys }}
      (App (App (App (Val (@! subVV)) (Val #(slice.slice z w64 (W64 0) k)))
        (Val #(slice.slice z w64 (W64 0) k))) (Val #y))
    {{ (c : w64), RET #c; ∃ rs : List w64, z ↦* rs ∗ y ↦*{dq} ys ∗
        ⌜pendingBorrow rs (sint.nat k) c (natValue zs - natValue ys)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz, Hy⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  ihave %ly := ownSlice_len $$ Hy
  have h : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len := by word
  icases (ownSlice_split_all k z _ zs h).1 $$ Hz with ⟨Hlo, Hhi⟩
  wp_apply wp_inplace_subVV wp_vec _ y _ ys dq (by rw [(slice_prefix_len _ _).1, hk])
    $$ [$Hlo $Hy] as %c ⟨%lo, Hlo, Hy, %hc⟩
  ihave %ll := ownSlice_len $$ Hlo
  have l : lo.length = sint.nat k := by rw [ll.1, (slice_prefix_len _ _).1]
  ihave Hz := combine_words z k lo _ l h $$ [$Hlo $Hhi]
  iapply HΦ
  iexists _
  iframe
  ipureintro
  refine ⟨Int.sub_nonneg.mpr hv, ?_⟩
  rw [natValue_append, l, split_value zs (sint.nat k) (by word)]
  rw [l] at hc
  omega


/-- This covers both decrementing qhat and forwarding the borrow from subVV. -/
theorem wp_sub_word (wp_word : subVW.spec (GF := GF) (hG := hG))
    (z : GoSlice) (zs : List w64) (c : w64) (hc : uint.Z c ≤ natValue zs) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs }}
      (App (App (App (Val (@! subVW)) (Val #z)) (Val #z)) (Val #c))
    {{ RET #(W64 0); ∃ rs : List w64, z ↦* rs ∗ ⌜natValue rs = natValue zs - uint.Z c⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  have h := wp_word z z c zs zs (DFrac.own 1) rfl (fun _ => rfl)
  simp only [otherWords, ↓reduceIte] at h
  wp_apply h $$ [Hz] as %f ⟨%rs, Hr, -, %hr⟩
  · iframe
  ihave %lr := ownSlice_len $$ Hr
  have he := hr.2
  rw [lz.1, ← lr.1] at he
  obtain ⟨rfl, hout⟩ := no_borrow _ _ _ (Int.sub_nonneg.mpr hc) he
  iapply HΦ
  iexists rs
  iframe
  ipureintro; exact hout

theorem wp_sub_suffix (wp_word : subVW.spec (GF := GF) (hG := hG))
    (z : GoSlice) (zs : List w64) (k c : w64) (result : Int)
    (hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z z.len)
    (hb : pendingBorrow zs (sint.nat k) c result) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ z ↦* zs }}
      (App (App (App (Val (@! subVW)) (Val #(slice.slice z w64 k z.len)))
        (Val #(slice.slice z w64 k z.len))) (Val #c))
    {{ RET #(W64 0); ∃ rs : List w64, z ↦* rs ∗ ⌜natValue rs = result⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hz⟩ HΦ
  ihave %lz := ownSlice_len $$ Hz
  have hle : sint.nat k ≤ zs.length := by word
  have ll : (zs.take (sint.nat k)).length = sint.nat k := by
    rw [List.length_take, Nat.min_eq_left hle]
  icases (ownSlice_split_all k z _ zs hk).1 $$ Hz with ⟨Hlo, Hhi⟩
  wp_apply wp_sub_word wp_word _ _ c (hb.available hle) $$ [$Hhi] as ⟨%hi, Hhi, %hh⟩
  ihave Hz := combine_words z k _ _ ll hk $$ [$Hlo $Hhi]
  iapply HΦ
  iexists _
  iframe
  ipureintro
  rw [natValue_append, ll, hh, Int.mul_sub, ← Int.add_sub_assoc, ← split_value zs _ hle]
  exact hb.2

end Perennial.math.big
