/-
The proof of `math/big.(*Int).Sign`.
-/
module

public import Perennial.Spec.math.big.Int__Sign
public import Perennial.Proof.math.big.Fractional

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

theorem math.big.Int.Sign.wp_frac (dq : DFrac) :
    math.big.Int.Sign.fracSpec (GF := GF) (hG := hG) dq := fun p z => by
  wp_start as H
  unfold ownInt
  icases H with ⟨%x, %ws, Hp, Hws, Hcap, %Hz, %Hnorm⟩
  icases readIntHeader _ _ _ $$ Hp with ⟨Hpn, Hpa, Hpc⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hws
  wp_auto
  wp_if_destruct
  · have hempty : ws = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [Hlen.1, Hif]
      rfl
    have hz : z = 0 := by simpa [hempty, natValue] using Hz
    rw [hz, Int.sign_zero]
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists x, ws
    iframe
    ipureintro
    exact ⟨hz ▸ Hz, Hnorm⟩
  have hne : ws ≠ [] := by
    rintro rfl
    apply Hif
    simp at Hlen
    word
  -- A normalized nonempty magnitude is positive, regardless of its word count.
  have hpos := natValue_pos ws hne Hnorm.1
  cases Hneg : x.neg'
  case' false => rw [Int.sign_eq_one_of_pos (by simp [Hz, Hneg, hpos])]
  case' true => rw [Int.sign_eq_neg_one_of_neg (by simp [Hz, Hneg, hpos])]
  all_goals
    wp_auto
    ihave Hp := Hpc $$ Hpn Hpa
    iapply HΦ
    iexists x, ws
    iframe
    ipureintro
    exact ⟨Hz, Hnorm⟩

theorem math.big.Int.Sign.wp_proof :
    math.big.Int.Sign.spec (GF := GF) (hG := hG) :=
  math.big.Int.Sign.wp_frac (.own 1)

end proof

end Perennial
