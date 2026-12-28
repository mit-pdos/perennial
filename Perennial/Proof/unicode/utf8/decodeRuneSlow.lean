/-
The proof of `unicode/utf8.decodeRuneSlow`.
-/
module

public import Perennial.Spec.unicode.utf8.decodeRuneSlow
public import Perennial.Proof.unicode.utf8.Decode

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

set_option hygiene false in
/-- `p[k]`, the byte `b` of `p`'s bytes. -/
local macro "slow_load " k:num b:ident : tactic => `(tactic| (
  try wp_auto
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 $k) ∧ sint.Z (W64 $k) < sint.Z p.len from
    ⟨by decide, by simp only [List.length_cons] at *; word⟩)]
  wp_apply wp_load_slice_index p (sint.Z (W64 $k)) _ dq $b (by decide) $$ [Hp] as Hp
  · iframe Hp; ipureintro; rfl
  try wp_auto))

set_option maxRecDepth 100000 in
set_option linter.unusedSimpArgs false in
theorem unicode.utf8.decodeRuneSlow.wp_proof :
    unicode.utf8.decodeRuneSlow.spec (GF := GF) (hG := hG) := by
  intro p s dq
  wp_start as Hp
  ihave %Hlen := ownSlice_len $$ Hp
  ihave #Hinit := unicode.utf8.isInit_access $$ Hpkg
  icases Hinit with ⟨#Hfirst, #Hacc⟩
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iframe Hp
    ipureintro
    have hs : s = [] := by apply List.eq_nil_of_length_eq_zero; word
    exact ⟨Or.inl ⟨hs, rfl⟩, fun h => absurd hs h⟩
  obtain ⟨c, rest, rfl⟩ : ∃ c rest, s = c :: rest := by
    cases s with
    | nil => exfalso; simp only [List.length_nil] at Hlen; word
    | cons c rest => exact ⟨c, rest, rfl⟩
  slow_load 0 c
  have hci : sint.Z (W64 (uint.Z c)) = uint.Z c := by word
  have hlen256 : unicode.utf8.firstVal.arr.length = 256 := rfl
  have hcl : (sint.Z (W64 (uint.Z c))).toNat < unicode.utf8.firstVal.arr.length := by
    rw [hlen256]; word
  rw [ite_eq_left (by word)]
  icases array_acc (V := w8) (globalAddr unicode.utf8.first) (sint.Z (W64 (uint.Z c))) _ _ _
    (unicode.utf8.firstVal.arr[(sint.Z (W64 (uint.Z c))).toNat]) (by word)
    (List.getElem?_eq_getElem hcl) $$ Hfirst with ⟨Hx, -⟩
  have hok := List.all_eq_true.mp unicode.utf8.firstVal_ok _ (List.getElem_mem hcl)
  have hcls := unicode.utf8.firstVal_class_of c _ _ (unicode.utf8.idx_byte c) hcl rfl
  generalize hxdef : unicode.utf8.firstVal.arr[(sint.Z (W64 (uint.Z c))).toNat] = x at hok hcls ⊢
  clear hxdef hcl hci
  have hx7 := unicode.utf8.toNat_and_7 x
  wp_auto
  wp_if_destruct
  · slow_load 0 c
    iapply HΦ; iframe Hp; ipureintro
    refine ⟨Or.inr ⟨List.cons_ne_nil _ _, by word, by simp only [List.length_cons]; word⟩, fun _ => ?_⟩
    simp only [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 2) = 2 from rfl,
      show sint.nat (W64 3) = 3 from rfl, show sint.nat (W64 4) = 4 from rfl]
    exact unicode.utf8.slow_as c x rest hcls (by word)
  have hxlt : x.toNat < 240 := by word
  have hsz2 : 2 ≤ x.toNat % 8 := by have := hcls.2 hxlt; omega
  have hai : (sint.Z (W64 (uint.Z (x >>> W64 4)))).toNat < unicode.utf8.acceptRangesVal.arr.length := by
    rw [show unicode.utf8.acceptRangesVal.arr.length = 16 from rfl, unicode.utf8.idx_shr4]; omega
  rw [ite_eq_left (by word)]
  icases array_acc (globalAddr unicode.utf8.acceptRanges) (sint.Z (W64 (uint.Z (x >>> W64 4)))) _ _ _
    (unicode.utf8.acceptRangesVal.arr[(sint.Z (W64 (uint.Z (x >>> W64 4)))).toNat]) (by word)
    (List.getElem?_eq_getElem hai) $$ Hacc with ⟨Ha, -⟩
  have hacc := unicode.utf8.acceptVal_of x _ _ (unicode.utf8.idx_shr4 x) hai rfl
  generalize hardef : unicode.utf8.acceptRangesVal.arr[(sint.Z (W64 (uint.Z (x >>> W64 4)))).toNat] = ar
    at hacc ⊢
  clear hardef hai hok
  wp_auto
  wp_if_destruct
  · iapply HΦ; iframe Hp; ipureintro
    refine ⟨Or.inr ⟨List.cons_ne_nil _ _, by word, by simp only [List.length_cons]; word⟩, fun _ => ?_⟩
    simp only [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 2) = 2 from rfl,
      show sint.nat (W64 3) = 3 from rfl, show sint.nat (W64 4) = 4 from rfl]
    exact unicode.utf8.slow_short c x rest hcls hxlt (by simp only [List.length_cons] at *; word)
  have hn : uint.Z (x &&& W8 7) ≤ (c :: rest).length := by
    have := Hif; have hL := Hlen; simp only [List.length_cons] at this hL ⊢; word
  obtain ⟨c1, rest, rfl⟩ : ∃ c1 rest', rest = c1 :: rest' := by
    cases rest with
    | nil => exfalso; simp only [List.length_cons, List.length_nil] at hn; word
    | cons c1 rest' => exact ⟨c1, rest', rfl⟩
  slow_load 1 c1
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals try (
    iapply HΦ; iframe Hp; ipureintro
    refine ⟨Or.inr ⟨List.cons_ne_nil _ _, by word, by simp only [List.length_cons]; word⟩, fun _ => ?_⟩
    simp only [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 2) = 2 from rfl,
      show sint.nat (W64 3) = 3 from rfl, show sint.nat (W64 4) = 4 from rfl]
    first
      | exact unicode.utf8.slow_bad1 c x c1 rest _ _ hcls hacc hxlt
          (by simp only [List.length_cons] at *; word) (Classical.byContradiction fun hc => by simp only [not_or, Nat.not_lt] at hc; word)
      | exact unicode.utf8.slow_ok2 c x c1 rest _ _ hcls hacc hxlt (by word) ⟨by word, by word⟩)
  obtain ⟨c2, rest, rfl⟩ : ∃ c2 rest', rest = c2 :: rest' := by
    cases rest with
    | nil => exfalso; simp only [List.length_cons, List.length_nil] at hn; word
    | cons c2 rest' => exact ⟨c2, rest', rfl⟩
  slow_load 2 c2
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals try (
    iapply HΦ; iframe Hp; ipureintro
    refine ⟨Or.inr ⟨List.cons_ne_nil _ _, by word, by simp only [List.length_cons]; word⟩, fun _ => ?_⟩
    simp only [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 2) = 2 from rfl,
      show sint.nat (W64 3) = 3 from rfl, show sint.nat (W64 4) = 4 from rfl]
    first
      | exact unicode.utf8.slow_bad2 c x c1 c2 rest hcls hxlt (by word)
          (Classical.byContradiction fun hc => by simp only [not_or, Nat.not_lt] at hc; word)
      | exact unicode.utf8.slow_ok3 c x c1 c2 rest _ _ hcls hacc hxlt (by word) (by word)
          ⟨by word, by word⟩ ⟨by word, by word⟩)
  obtain ⟨c3, rest, rfl⟩ : ∃ c3 rest', rest = c3 :: rest' := by
    cases rest with
    | nil => exfalso; simp only [List.length_cons, List.length_nil] at hn; word
    | cons c3 rest' => exact ⟨c3, rest', rfl⟩
  slow_load 3 c3
  repeat' (first | wp_if_destruct | wp_auto)
  all_goals try (
    iapply HΦ; iframe Hp; ipureintro
    refine ⟨Or.inr ⟨List.cons_ne_nil _ _, by word, by simp only [List.length_cons]; word⟩, fun _ => ?_⟩
    simp only [show sint.nat (W64 1) = 1 from rfl, show sint.nat (W64 2) = 2 from rfl,
      show sint.nat (W64 3) = 3 from rfl, show sint.nat (W64 4) = 4 from rfl]
    first
      | exact unicode.utf8.slow_bad3 c x c1 c2 c3 rest hcls hxlt (by word)
          (Classical.byContradiction fun hc => by simp only [not_or, Nat.not_lt] at hc; word)
      | exact unicode.utf8.slow_ok4 c x c1 c2 c3 rest _ _ hcls hacc hxlt (by word)
          ⟨by word, by word⟩ ⟨by word, by word⟩ ⟨by word, by word⟩)

end proof

end Perennial
