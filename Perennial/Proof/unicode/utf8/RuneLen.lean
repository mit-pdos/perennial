/-
The proof of `unicode/utf8.RuneLen`.
-/
module

public import Perennial.Spec.unicode.utf8.RuneLen
public import Perennial.Proof.unicode.utf8.Encode

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : unicode.utf8.Assumptions]

/-- The length of the encoding, in the ranges `RuneLen` tests. -/
private theorem unicode.utf8.RuneLen.len (r : w32) (h0 : 0 ≤ sint.Z r) (hs : ¬ (0xD800 ≤ sint.Z r ∧ sint.Z r ≤ 0xDFFF))
    (hm : sint.Z r ≤ 0x10FFFF) :
    (go.runeString (sint.Z r)).length =
      if sint.Z r ≤ 127 then 1 else if sint.Z r ≤ 2047 then 2 else if sint.Z r ≤ 65535 then 3 else 4 := by
  have hr : sint.Z r = (r.toNat : Int) := by word
  rw [unicode.utf8.runeString_eq]
  unfold unicode.utf8.encodeNat
  repeat' split
  all_goals (first | rfl | omega)

/-- The spec's value, by the ranges `RuneLen` tests. -/
private theorem unicode.utf8.RuneLen.val (r : w32) :
    (if 0 ≤ sint.Z r ∧ sint.Z r < 0xD800 ∨ 0xDFFF < sint.Z r ∧ sint.Z r ≤ 0x10FFFF
      then W64 (go.runeString (sint.Z r)).length else W64 (-1)) =
    (if sint.Z r < 0 then W64 (-1) else if sint.Z r ≤ 127 then W64 1 else if sint.Z r ≤ 2047 then W64 2
      else if 0xD800 ≤ sint.Z r ∧ sint.Z r ≤ 0xDFFF then W64 (-1) else if sint.Z r ≤ 65535 then W64 3
      else if sint.Z r ≤ 0x10FFFF then W64 4 else W64 (-1)) := by
  by_cases h : 0 ≤ sint.Z r ∧ sint.Z r < 0xD800 ∨ 0xDFFF < sint.Z r ∧ sint.Z r ≤ 0x10FFFF
  · rw [ite_eq_left h, unicode.utf8.RuneLen.len r (by omega) (by omega) (by omega),
      ite_eq_right (by omega : ¬ sint.Z r < 0)]
    by_cases h1 : sint.Z r ≤ 127
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : sint.Z r ≤ 2047
    · rw [ite_eq_left h2, ite_eq_left h2]; rfl
    rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right (by omega : ¬ (0xD800 ≤ sint.Z r ∧ sint.Z r ≤ 0xDFFF))]
    by_cases h3 : sint.Z r ≤ 65535
    · rw [ite_eq_left h3, ite_eq_left h3]; rfl
    rw [ite_eq_right h3, ite_eq_right h3, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right h]
    repeat' split
    all_goals first
      | rfl
      | (exfalso; omega)

theorem unicode.utf8.RuneLen.wp_proof : unicode.utf8.RuneLen.spec (GF := GF) (hG := hG) := by
  intro r
  rw [unicode.utf8.RuneLen.val r]
  generalize hv : (if sint.Z r < 0 then W64 (-1) else _) = v
  wp_start
  wp_auto
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals (
    simp only [@eq_comm Bool true, decide_eq_true_eq] at *
    repeat' split at hv
    all_goals first
      | (exfalso; word)
      | (subst hv; iapply HΦ; itrivial))

end proof

end Perennial
