/-
The proof of `(*Page).leafPageElements`: `unsafe.Slice` of the elements after the header.
-/
module

public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.unsafememory.Page__leafPageElements
public import Perennial.Spec.github_com.mit_pdos.perennial.goose.testdata.examples.unsafememory.unsafeAdd

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std OFE
open github_com.mit_pdos.perennial.goose.testdata.examples.unsafememory

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

theorem github_com.mit_pdos.perennial.goose.testdata.examples.unsafememory.Page.leafPageElements.wp_proof
    (wp_unsafeAdd : github_com.mit_pdos.perennial.goose.testdata.examples.unsafememory.unsafeAdd.spec (GF := GF) (hG := hG)) :
    github_com.mit_pdos.perennial.goose.testdata.examples.unsafememory.Page.leafPageElements.spec (GF := GF) (hG := hG) := by
  intro p hdr dq
  wp_start as ⟨Hp, %H⟩
  have hnn : p ≠ null := by intro h; subst h; simp [null] at H
  icases typedPointsto_split _ _ _ $$ Hp with Hp
  simp only [TypedPointsto.typedPointstoDef]
  icases Hp with ⟨Hid, Hflags, Hcount, Hoverflow, -⟩
  have hc : 0 ≤ uint.Z hdr.count' := by simp [uint.Z]
  have h16 : sint.Z (W64 16) = 16 := rfl
  wp_auto
  wp_if_destruct
  · simp only [show (hdr.count' = W16 0) = True from eq_true Hif, ↓reduceIte]
    iapply HΦ
    iapply typedPointsto_combine _ _ _ hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  · wp_apply wp_unsafeAdd
    · ipureintro; rw [h16]; simp only [Loc.add]; omega
    have hcl := hdr.count'.isLt
    have hz : sint.Z (W64 (uint.Z hdr.count')) = uint.Z hdr.count' := by
      simp only [uint.Z] at *; word
    wp_apply wp_unsafe_slice (sz := 16) (p +ₗ sint.Z (W64 16)) _ (W64 (uint.Z hdr.count'))
      (go.convert_int_to_int64 _) (isPanic_intoVal _) (by omega)
      (by rw [h16]; simp only [Loc.add]; omega)
      (by rw [hz, h16]; simp only [Loc.add]; push_cast; omega) (by decide)
    simp only [show (hdr.count' = W16 0) = False from eq_false Hif, ↓reduceIte]
    rw [h16]
    iapply HΦ
    iapply typedPointsto_combine _ _ _ hnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe

end proof

end Perennial
