/-
The proof of `slices.SortStableFunc`.
-/
module

public import Perennial.Spec.slices.SortStableFunc
public import Perennial.Spec.slices.stableCmpFunc

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : slices.Assumptions]

theorem slices.SortStableFunc.wp_proof
    (wp_stableCmpFunc : slices.stableCmpFunc.spec (GF := GF) (hG := hG)) :
    slices.SortStableFunc.spec (GF := GF) (hG := hG) := by
  refine and_of_right (fun wp_on => ?_) ?_
  · intro E _ _ Et _ R S _ data cmp_code xs SWO
    wp_start_folded as H
    iNamed H
    ihave #Hcmp' := cmpImplements_on R (fun _ => True) cmp_code $$ Hcmp
    wp_apply wp_on R (fun _ => True) data cmp_code xs SWO $$ [Hxs] with %xs' Hpost
    · iframe Hxs; iframe #; ipureintro; exact ⟨Hlength_bound, fun _ _ => trivial⟩
    iapply HΦ
    iexact Hpost
  intro E _ _ Et _ R D S _ data cmp_code xs SWO
  wp_start as H
  iNamed H
  wp_auto
  ihave %Hlen := ownSlice_len _ _ _ $$ Hxs
  wp_apply wp_stableCmpFunc R D data data.len cmp_code xs $$ [Hxs]
    with %xs' ⟨Hxs, %Hperm, %Hsorted, %Hstable⟩
  · iframe Hxs; iframe #; ipureintro; exact ⟨HD, by word⟩
  iapply HΦ
  iframe Hxs
  ipureintro
  refine ⟨Hperm, ?_, Hstable⟩
  intro i j xi xj Hi Hj Hij
  apply isSortedSeg_is_sorted R xs' _ i j xi xj Hij Hi Hj
  rw [← Hperm.length_eq, Hlen.1]
  exact Hsorted

end proof

end Perennial
