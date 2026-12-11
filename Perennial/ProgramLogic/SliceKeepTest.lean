/-
What an append chain keeps of its input slice (regression test).

`append(append(buf, a...), b...)` either worked in `buf`'s array (the result is `buf[0:N]`, with
`buf`'s pointer and capacity) or gives `buf` back (`sliceKeep`): `wp_slice_append_keep` for each
`append`, `sliceKeep_trans` to chain them, and `sliceKeep_fit` when the result fits `buf`'s
capacity, as for an encoder that reuses one buffer.
-/
module

public import Perennial.Golang.Theory.Slice

@[expose] public section

namespace Perennial
namespace SliceKeepTest

open Iris Iris.BI Iris.ProofMode

section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [GoSemanticsFunctions] [go.PreSemantics]

/-- Two appends onto `buf` whose result fits `buf`'s capacity work in `buf`'s array. -/
theorem append2_keep (buf a b : GoSlice) (vs xs ys : List w8) (dq : DFrac)
    (hfit : (vs.length + xs.length + ys.length : Int) ≤ sint.Z buf.cap) (Φ : val → IProp GF) :
    buf ↦* vs ∗ ownSliceCap w8 buf (DFrac.own 1) ∗ a ↦*{dq} xs ∗ b ↦*{dq} ys ∗
      (∀ s' : GoSlice, s' ↦* (vs ++ xs ++ ys) -∗
        ⌜s'.ptr = buf.ptr ∧ s'.cap = buf.cap⌝ -∗ Φ #s') ⊢
      WP (App (App (Val #(functions go.append [go.SliceType go.byte]))
        (App (App (Val #(functions go.append [go.SliceType go.byte])) (Val #buf)) (Val #a)))
        (Val #b)) {{ Φ }} := by
  iintro ⟨Hbuf, Hcap, Ha, Hb, H⟩
  ihave %Hwf := ownSlice_wf _ _ _ $$ Hbuf
  wp_apply wp_slice_append_keep (V := w8) buf vs a xs dq $$ [Hbuf Hcap Ha]
    as %s1 ⟨Hs1, Hcap1, -, Hk1⟩
  · iframe
  ihave %Hwf1 := ownSlice_wf _ _ _ $$ Hs1
  wp_apply wp_slice_append_keep (V := w8) s1 (vs ++ xs) b ys dq $$ [Hs1 Hcap1 Hb]
    as %s2 ⟨Hs2, -, -, Hk2⟩
  · iframe
  ihave Hk := sliceKeep_trans (V := w8) buf s1 s2 Hwf.1 $$ [Hk1 Hk2]
  · iframe
  ihave %Hl2 := ownSlice_len _ _ _ $$ Hs2
  ihave %Hp := sliceKeep_fit (V := w8) buf s2 (by simp only [List.length_append] at Hl2; word) $$ Hk
  iapply H $$ %s2 Hs2 %Hp

end

/--
info: 'Perennial.SliceKeepTest.append2_keep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms append2_keep

end SliceKeepTest
end Perennial
