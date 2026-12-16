/-
The two accumulators in basicSqr hold the diagonal squares and one
copy of each off-diagonal product, respectively.
-/
module

public import Perennial.Proof.math.big.LeftShift
public import Perennial.Spec.math.big.addMulVVWW
public import Perennial.Spec.math.big.addVV

@[expose] public section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

theorem no_carry (rs : List w64) (c : w64) (v : Int) (hv : v < radix rs.length)
    (he : natValue rs + radix rs.length * uint.Z c = v) : natValue rs = v := by
  have hn := natValue_nonneg rs
  have hp := natValue_lt_radix rs
  by_cases hc : c = W64 0
  · rw [hc, show uint.Z (W64 0) = 0 from rfl, Int.mul_zero, Int.add_zero] at he
    exact he
  have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ uint.Z c by word)
    (show 0 ≤ radix rs.length by omega)
  omega

theorem radix_twice (i : Nat) : radix (2*i) = radix i * radix i := by
  rw [show 2*i = i+i by omega]
  exact Int.pow_add _ _ _

theorem square_fits (xs : List w64) : natValue xs * natValue xs < radix (2 * xs.length) := by
  have h := natValue_lt_radix xs
  have h0 := natValue_nonneg xs
  rw [radix_twice]
  exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt h) h0)
    (Int.mul_lt_mul_of_pos_left h (by omega))

theorem square_store (zs : List w64) (i : Nat) (hi lo d : w64) (hb : 2*i+1 < zs.length)
    (h : uint.Z lo + 2^64 * uint.Z hi = uint.Z d * uint.Z d) :
    natValue (((zs.set (2*i+1) hi).set (2*i) lo).take (2*(i+1))) =
      natValue (zs.take (2*i)) + radix i * radix i * (uint.Z d * uint.Z d) := by
  rw [show 2*(i+1) = 2*i+1+1 by omega, natValue_take_step _ _ hi (by
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self hb]),
    natValue_store_step _ _ _ (by simp; omega), List.take_set_of_le (by omega),
    radix_succ, radix_twice, ← h]
  grind

theorem square_cross (ts out xs : List w64) (i : Nat) (d c : w64)
    (ht : ts.length = 2*i) (ho : out.length = i)
    (hv : natValue out + radix i * uint.Z c =
      natValue (ts.drop i) + natValue (xs.take i) * uint.Z d + uint.Z (W64 0)) :
    natValue (ts.take i ++ out ++ [c, W64 0]) =
      natValue ts + radix i * (natValue (xs.take i) * uint.Z d) := by
  have h := natValue_append (ts.take i) (ts.drop i)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h
  rw [List.append_assoc, natValue_append, natValue_append, List.length_take,
    Nat.min_eq_left (by omega), ho, natValue, natValue, natValue]
  rw [show uint.Z (W64 0) = 0 from rfl] at hv ⊢
  grind

theorem square_step (xs zs ts out : List w64) (i : Nat) (hi lo d c : w64)
    (hb : 2*i+1 < zs.length) (ht : ts.length = 2*i) (ho : out.length = i)
    (hd : xs[i]? = some d)
    (hdiag : uint.Z lo + 2^64 * uint.Z hi = uint.Z d * uint.Z d)
    (hcross : natValue out + radix i * uint.Z c =
      natValue (ts.drop i) + natValue (xs.take i) * uint.Z d + uint.Z (W64 0))
    (h : natValue (zs.take (2*i)) + 2 * natValue ts =
      natValue (xs.take i) * natValue (xs.take i)) :
    natValue (((zs.set (2*i+1) hi).set (2*i) lo).take (2*(i+1))) +
      2 * natValue (ts.take i ++ out ++ [c, W64 0]) =
      natValue (xs.take (i+1)) * natValue (xs.take (i+1)) := by
  rw [square_store _ _ _ _ _ hb hdiag, square_cross _ _ _ _ _ _ ht ho hcross,
    natValue_take_step _ _ _ hd]
  grind

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

omit package_sem in
theorem wp_square_row (wp_addMulVVWW : addMulVVWW.spec (GF := GF) (hG := hG))
    (t x : GoSlice) (ts tail xs : List w64) (dq : DFrac) (j d : w64)
    (hj : 0 < sint.Z j ∧ sint.Z j < sint.Z x.len)
    (ht : ts.length = 2 * sint.nat j)
    (hb : sint.Z t.len = 2 * sint.Z x.len) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗ t ↦* (ts ++ tail) ∗ x ↦*{dq} xs }}
      (App (App (App (App (App (Val (@! addMulVVWW))
        (Val #(slice.slice t w64 j (W64 2 * j)))) (Val #(slice.slice t w64 j (W64 2 * j))))
        (Val #(slice.slice x w64 (W64 0) j))) (Val #d)) (Val #(W64 0)))
    {{ (c : w64), RET #c; ∃ out : List w64,
        t ↦* (ts.take (sint.nat j) ++ out ++ tail) ∗ x ↦*{dq} xs ∗
        ⌜out.length = sint.nat j ∧ natValue out + radix (sint.nat j) * uint.Z c =
          natValue (ts.drop (sint.nat j)) + natValue (xs.take (sint.nat j)) * uint.Z d +
            uint.Z (W64 0)⌝ }} := by
  iintro %Φ ⟨#Hpkg, Ht, Hx⟩ HΦ
  let i := sint.nat j
  let k := W64 2 * j
  let mid := slice.slice t w64 j k
  let xl := slice.slice x w64 (W64 0) j
  have hk : 0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z t.len := by unfold k; word
  have lk : ts.length = sint.nat k := by rw [ht]; unfold k; word
  have bx : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z x.len := by omega
  have bt : 0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z k := by unfold k; word
  have he : mid.len = j := by change k - j = j; unfold k; word
  have lm : (ts.drop i).length = i := by rw [List.length_drop]; unfold i; omega
  have ll : (ts.take i).length = i := by rw [List.length_take, Nat.min_eq_left (by unfold i; omega)]
  ihave %hx := ownSlice_len $$ Hx
  icases (ownSlice_split_all j x dq xs bx).1 $$ Hx with ⟨Hxl, Hxh⟩
  icases (ownSlice_split_all k t _ _ hk).1 $$ Ht with ⟨Ht, Htail⟩
  rw [← lk, List.take_left, List.drop_left]
  icases (ownSlice_split j t _ ts (W64 0) k ⟨by decide, by word, bt.2⟩).1 $$ Ht with ⟨Hlo, Hm⟩
  rw [show sint.nat j - sint.nat (W64 0) = i by unfold i; word]
  ihave %hne := words_ne mid xl (ts.drop i) (xs.take i) dq (by rw [lm]; unfold i; word)
    (by rw [List.length_take, hx.1]; unfold i; word) $$ [$Hm $Hxl]
  have h := wp_addMulVVWW mid mid xl (ts.drop i) (ts.drop i) (xs.take i)
    (DFrac.own 1) dq d (W64 0) rfl ((slice_prefix_len x j).1.trans he.symm)
    (fun _ => rfl) (fun h => absurd h hne)
  simp only [otherWords, ↓reduceIte, ite_eq_right hne] at h
  wp_apply h $$ [Hm Hxl] as %c ⟨%out, Hm, -, Hxl, %hv⟩
  · iframe
  ihave %lo := ownSlice_len $$ Hm
  have le : out.length = i := by rw [lo.1, he]
  iapply HΦ
  iexists out
  isplitl [Hlo Hm Htail]
  · iapply join_window t j k _ _ _ ⟨bt.1, bt.2, hk.2⟩ ll (by unfold i at *; omega)
    iframe
  isplitl
  · iapply (ownSlice_split_all j x dq xs bx).2
    iframe
  ipureintro
  rw [lm] at hv
  exact ⟨le, hv⟩

end Perennial.math.big
