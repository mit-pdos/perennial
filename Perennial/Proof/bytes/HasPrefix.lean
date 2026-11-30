/-
The proof of `bytes.HasPrefix`.
-/
module

public import Perennial.Spec.bytes.HasPrefix
public import Perennial.Spec.bytes.Equal

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : bytes.Assumptions]

theorem bytes.HasPrefix.wp_proof
    (wp_Equal : bytes.Equal.spec (GF := GF) (hG := hG)) :
    bytes.HasPrefix.spec (GF := GF) (hG := hG) := by
  intro s pre ds dp bs ps
  wp_start
  icases Hpre with ⟨Hs, Hp⟩
  ihave %Hlens := ownSlice_len $$ Hs
  ihave %Hlenp := ownSlice_len $$ Hp
  ihave %Hwf := ownSlice_wf $$ Hs
  wp_auto
  wp_if_destruct
  · have hk : 0 ≤ sint.Z pre.len ∧ sint.Z pre.len ≤ sint.Z s.len := ⟨Hlenp.2, by omega⟩
    icases (ownSlice_split_all pre.len s ds bs hk).1 $$ Hs with ⟨Hs1, Hs2⟩
    have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z pre.len ∧ sint.Z pre.len ≤ sint.Z s.cap :=
      ⟨by decide, Hlenp.2, by omega⟩
    simp only [hb, _root_.and_self, ↓reduceIte]
    wp_auto
    wp_apply wp_Equal $$ [$Hpkg $Hs1 $Hp] as ⟨Hs1, Hp⟩
    have hn : sint.nat pre.len = ps.length := Hlenp.1.symm
    have h : decide (List.take ps.length bs = ps) = decide (ps <+: bs) := by
      simp only [List.prefix_iff_eq_take, eq_comm]
    rw [hn, h]
    iapply HΦ
    iframe Hp
    iapply (ownSlice_split_all pre.len s ds bs hk).2
    rw [hn]
    iframe Hs1 Hs2
  · have h : (false : Bool) = decide (ps <+: bs) := by
      symm; rw [decide_eq_false_iff_not]
      intro hp; have := hp.length_le; word
    rw [h]
    iapply HΦ
    iframe Hs Hp

end proof

end Perennial
