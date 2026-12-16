/-
The proof of `math/big.divWVW`.
-/
module

public import Perennial.Spec.math.big.divWVW
public import Perennial.Spec.math.big.reciprocalWord
public import Perennial.Spec.math.big.divWW
public import Perennial.Spec.math.bits.Div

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

theorem math.big.divWVW.wp_proof
    (wp_Div : math.bits.Div.spec (GF := GF) (hG := hG))
    (wp_reciprocalWord : math.big.reciprocalWord.spec (GF := GF) (hG := hG))
    (wp_divWW : math.big.divWW.spec (GF := GF) (hG := hG)) :
    math.big.divWVW.spec (GF := GF) (hG := hG) := fun z x zs xs dx xn y hx ax hy => by
  wp_start as ⟨Hz, Hx⟩
  ihave %hz := ownSlice_len $$ Hz
  ihave %lx := otherWords_length z x zs xs dx hx hz.1 ax $$ Hx
  wp_auto
  wp_if_destruct
  · have ex : xs.length = 1 := by word
    have ez : zs.length = 1 := by omega
    let w := xs[0]'(by omega)
    rw [ite_eq_left (by word)]
    wp_apply wp_read_input z x zs xs dx _ w (by decide) (List.getElem?_eq_getElem (by word))
      (fun h => by rw [ax h]) $$ [$Hz $Hx] as ⟨Hz, Hx⟩
    wp_apply wp_Div xn w y hy as %q %r %hr
    rw [ite_eq_left (by word)]
    wp_apply wp_store_slice_index z (sint.Z (W64 0)) zs q $$ [Hz] as Hz
    · iframe; ipureintro; word
    iapply HΦ
    iexists _
    iframe
    ipureintro
    have hx1 : xs = [w] := by
      simpa [w, List.drop_eq_nil_of_le (Nat.le_of_eq ex)] using
        (List.drop_eq_getElem_cons (show 0 < xs.length by omega))
    have hz1 : zs.set 0 q = [q] := by
      cases zs with
      | nil => simp at ez
      | cons a zs =>
        simp at ez
        subst zs
        rfl
    rw [hz1, hx1]
    simp only [natValue, Int.mul_zero, Int.add_zero, List.length_singleton, radix, Int.pow_one]
    exact ⟨by have := hr.1; omega, hr.2⟩
  wp_apply wp_reciprocalWord y (by word) as %m %hm
  irename «rec» => Hrec
  -- Words above j already hold the quotient of the processed suffix.
  -- The next lower iteration takes its extra word from the current remainder.
  ihave HI : (∃ (j c : w64) (qs : List w64),
      "i" ∷ i_ptr ↦ j ∗ "r" ∷ r_ptr ↦ c ∗ "Hz" ∷ z ↦* qs ∗
      "%Hj" ∷ ⌜-1 ≤ sint.Z j ∧ sint.Z j < sint.Z z.len ∧ qs.length = zs.length ∧
        (∀ n, n < sint.nat (j + W64 1) → qs[n]? = zs[n]?) ∧ uint.Z c < uint.Z y ∧
        natValue (xs.drop (sint.nat (j + W64 1))) +
          radix (xs.length - sint.nat (j + W64 1)) * uint.Z xn =
          natValue (qs.drop (sint.nat (j + W64 1))) * uint.Z y + uint.Z c⌝ :
      IProp GF) $$ [i r Hz]
  · iexists z.len - W64 1, xn, zs
    iframe
    ipureintro
    refine ⟨by word, by word, rfl, fun _ _ => rfl, hy, ?_⟩
    rw [BitVec.sub_add_cancel, ← hz.1, ← lx, List.drop_length, List.drop_eq_nil_of_le (by omega),
      Nat.sub_self]
    simp [natValue, radix]
  wp_for HI
  wp_if_destruct
  · obtain ⟨_, hj, lq, ht, hc, he⟩ := Hj
    let k := sint.nat j
    have hk : k < xs.length := by unfold k; word
    have hq : k < qs.length := by omega
    have hk' : sint.nat (j + W64 1) = k + 1 := by unfold k; word
    rw [hk'] at ht he
    let w := xs[k]
    rw [ite_eq_left (by word)]
    wp_auto
    rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z x.len by word)]
    wp_apply wp_read_input z x qs xs dx _ w Hif (List.getElem?_eq_getElem hk)
      (fun h => by rw [ax h]; exact ht k (by omega)) $$ [$Hz $Hx] as ⟨Hz, Hx⟩
    wp_apply wp_divWW c w y m hc hm as %q %f %hf
    wp_apply wp_store_slice_index z (sint.Z j) qs q $$ [Hz] as Hz
    · iframe; ipureintro; word
    wp_for_post
    iframe
    iexists j - W64 1, f, qs.set k q
    iframe
    ipureintro
    rw [BitVec.sub_add_cancel]
    refine ⟨by word, by word, by simp [lq], ?_, hf.2, ?_⟩
    · intro n hn
      rw [List.getElem?_set_ne (by unfold k; omega)]
      exact ht n (by unfold k; omega)
    · change natValue (xs.drop k) + radix (xs.length - k) * uint.Z xn =
        natValue ((qs.set k q).drop k) * uint.Z y + uint.Z f
      rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons (show k < (qs.set k q).length by simp [hq]),
        List.getElem_set_self _, List.drop_set_of_lt (by omega),
        show xs.length - k = xs.length - (k+1) + 1 by omega, radix_succ, natValue, natValue]
      have := hf.1
      unfold w at this
      grind
  obtain ⟨hj, -, -, -, hc, he⟩ := Hj
  rw [show sint.nat (j + W64 1) = 0 by word, List.drop_zero, List.drop_zero, Nat.sub_zero] at he
  iapply HΦ
  iexists qs
  iframe
  ipureintro
  exact ⟨he, hc⟩

end proof

end Perennial
