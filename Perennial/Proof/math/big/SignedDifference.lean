/- Signed differences between Karatsuba halves. -/
module

public import Perennial.Proof.math.big.FixedDifference
public import Perennial.Spec.math.big.nat__cmp

@[expose] public section

noncomputable section

namespace Perennial.math.big

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

variable [package_sem : math.big.Assumptions]

/-- Subtract two nonnegative halves. The sign on exact cancellation
is false, and the caller recovers all words even after normalization. -/
theorem wp_sub_headers
    (wp_cmp : nat.cmp.spec (GF := GF) (hG := hG))
    (wp_make : nat.make.spec (GF := GF) (hG := hG))
    (wp_subVV : subVV.spec (GF := GF) (hG := hG))
    (wp_subVW : subVW.spec (GF := GF) (hG := hG))
    (wp_norm : nat.norm.spec (GF := GF) (hG := hG))
    (u v w : Loc) (z x y : GoSlice) (zs xs ys : List w64) (dx dy : DFrac)
    (lx : xs.length ≤ zs.length) (ly : ys.length ≤ zs.length)
    (nx : natNormalized xs) (ny : natNormalized ys) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.math.big ∗
       u ↦ Int'.mk false z ∗ v ↦ Int'.mk false x ∗ w ↦ Int'.mk false y ∗
       z ↦* zs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys }}
      (App (App (Val (u @!! go.GoType.PointerType Int'.ty @!! go!"Sub")) (Val #v)) (Val #w))
    {{ RET #u; ∃ (r : GoSlice) (rs : List w64) (sr : Bool),
       u ↦ Int'.mk sr r ∗ v ↦ Int'.mk false x ∗ w ↦ Int'.mk false y ∗
       z ↦* rs ∗ x ↦*{dx} xs ∗ y ↦*{dy} ys ∗
       ⌜r = slice.slice z w64 (W64 0) r.len ∧ 0 ≤ sint.Z r.len ∧ sint.Z r.len ≤ sint.Z z.len ∧
         natNormalized (rs.take (sint.nat r.len)) ∧ (sint.nat r.len = 0 → sr = false) ∧
         (if sr then -natValue (rs.take (sint.nat r.len)) else natValue (rs.take (sint.nat r.len))) =
           natValue xs - natValue ys⌝ }} := by
  wp_start as ⟨Hu, Hv, Hw, Hz, Hx, Hy⟩
  wp_auto
  wp_method_call
  wp_auto
  wp_apply wp_cmp x y xs ys dx dy (fun _ => nx) (fun _ => ny) $$ [$Hx $Hy] as ⟨Hx, Hy⟩
  wp_if_destruct
  all_goals
    wp_method_call
    wp_auto
  focus
    have hle : natValue ys ≤ natValue xs := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_neg_one_of_neg (by omega)] at Hif
      contradiction
    wp_apply wp_sub_scratch wp_make wp_subVV wp_subVW wp_norm z x y zs xs ys dx dy lx nx ny hle
      $$ [$Hz $Hx $Hy] as %r ⟨%rs, Hz, Hx, Hy, %hr⟩
  rotate_left
  focus
    have hle : natValue xs ≤ natValue ys := by
      apply Int.le_of_not_gt
      intro h
      rw [Int.sign_eq_one_of_pos (by omega)] at Hif
      contradiction
    wp_apply wp_sub_scratch wp_make wp_subVV wp_subVW wp_norm z y x zs ys xs dy dx ly ny nx hle
      $$ [$Hz $Hy $Hx] as %r ⟨%rs, Hz, Hy, Hx, %hr⟩
  all_goals
    have hb := hr.bounds
    have val := hr.result
    wp_if_destruct
    all_goals
      iapply HΦ
      iexists r, rs, _
      iframe
      ipureintro
      refine ⟨hr.prefix_eq, hb.1, hb.2, hr.normal, ?_, ?_⟩
      · first | exact fun _ => rfl | intro h; exfalso; word
      simp only [Bool.false_eq_true, ↓reduceIte]
      first | omega | rw [show sint.nat r.len = 0 by word, List.take_zero, natValue] at val ⊢; omega

end Perennial.math.big
