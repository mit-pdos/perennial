/-
The proof of `internal.reflectcore.mapLen`.
-/
module

public import Perennial.Spec.internal.reflectcore.mapLen_

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : internal.reflectcore.Assumptions]

theorem internal.reflectcore.mapLen.wp_proof :
    internal.reflectcore.mapLen.spec (GF := GF) (hG := hG) := by
  intro K V _ _ _ _ _ Kt Vt m dq E
  wp_start as Hm
  wp_auto
  unfold reflect.ownMapOrNil
  icases Hm with (Hm | %hm)
  · wp_apply wp_map_len_lt $$ Hm as ⟨Hm, %hs⟩
    iapply HΦ
    isplitl
    · ileft; iexact Hm
    · ipureintro; exact hs
  · obtain ⟨rfl, rfl⟩ := hm
    wp_auto
    rw [show W64 0 = W64 ((GMap.size (∅ : GMap K V) : Nat) : Int) by rw [GMap.map_size_empty]; rfl]
    iapply HΦ
    isplitl
    · iright; ipureintro; exact ⟨rfl, rfl⟩
    · ipureintro; rw [GMap.map_size_empty]; decide

end proof

end Perennial
