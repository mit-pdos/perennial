/-
The proof of `math/big.Int.Rand`.
-/
module

public import Perennial.Spec.math.big.Int__Rand
public import Perennial.Spec.math.big.nat__bitLen
public import Perennial.Spec.math.big.nat__random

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

theorem math.big.Int.Rand.wp_proof
    (wp_bitLen : math.big.nat.bitLen.spec (GF := GF) (hG := hG))
    (wp_random : math.big.nat.random.spec (GF := GF) (hG := hG)) :
    math.big.Int.Rand.spec (GF := GF) (hG := hG) := fun p r q z x => by
  wp_start as ⟨Hr, Hx, Hz⟩
  unfold ownInt
  icases Hx with ⟨%a, %ws, Hx, Hws, Hc, %hx, %hn, %hz⟩
  ihave %hl := ownSlice_len $$ Hws
  have hlen : (ws.length : _root_.Int) = sint.Z a.abs'.len := by rw [hl.1]; word
  wp_auto
  ihave %hw := ownSlice_wf $$ Hws
  by_cases h : p = q
  case' pos =>
    subst p
    simp only [↓reduceIte]
    irename Hx => Hp
  case' neg =>
    simp only [ite_eq_right h]
    icases Hz with ⟨%v, %vs, Hp, Hvs, Hvc, -⟩
  all_goals
    cases ha : a.neg'
    case' false =>
      wp_auto
      wp_if_destruct
      rotate_left
      focus
        have hp : 0 < sint.Z a.abs'.len := by word
        have hne : ws ≠ [] := by intro he; simp [he] at hlen; omega
        have hpos := natValue_pos ws hne hn
        wp_method_call
        wp_auto
        wp_apply wp_bitLen _ ws _ hn $$ [$Hws] as %b ⟨Hws, %hb⟩
        wp_method_call
        wp_auto
        have hb0 : 0 ≤ sint.Z b := by split at hb <;> omega
        first
        | wp_apply wp_random _ _ ws _ r b hp hb0 $$ [$Hr $Hws Hvs Hvc]
            as %u ⟨Hr, Hws, %ys, Hu, Huc, %hy⟩
          · split
            · ipureintro; trivial
            iexists _; iframe
        | wp_apply wp_random _ _ ws _ r b hp hb0 $$ [$Hr $Hws]
            as %u ⟨Hr, Hws, %ys, Hu, Huc, %hy⟩
          · rw [ite_eq_left (And.intro (show 0 < sint.Z a.abs'.cap by omega) (And.intro (by omega) rfl))]
            ipureintro; trivial
        iapply HΦ
        iframe Hr
        isplitr [Hp Hu Huc]
        · first
          | ipureintro; trivial
          | iexists a, ws; iframe; ipureintro; exact ⟨hx, hn, hz⟩
        iexists natValue ys
        isplitl [Hp Hu Huc]
        · iexists _, ys
          iframe
          ipureintro
          exact ⟨rfl, hy.1, fun _ => rfl⟩
        ipureintro
        simp [hx, ha, hpos, hy.2, natValue_nonneg]
      have hzero : ws = [] := List.eq_nil_of_length_eq_zero (by word)
      have hle : x ≤ 0 := by simp [hx, hzero, natValue]
    case' true =>
      wp_auto
      have hle : x ≤ 0 := by simpa [hx, ha] using natValue_nonneg ws
    all_goals
      iapply HΦ
      iframe Hr
      isplitr [Hp]
      · first
        | ipureintro; trivial
        | iexists a, ws; iframe; ipureintro; exact ⟨hx, hn, hz⟩
      iexists 0
      isplitl [Hp]
      · iexists _, ([] : List w64)
        iframe
        isplitl []; · iapply ownSlice_nil
        isplitl []; · iapply ownSliceCap_nil
        ipureintro
        exact ⟨rfl, by unfold natNormalized; decide, fun _ => rfl⟩
      ipureintro; simp [Int.not_lt.mpr hle]

end proof

end Perennial
